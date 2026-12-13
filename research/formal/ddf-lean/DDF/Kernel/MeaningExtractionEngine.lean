import Mathlib.Tactic
import DDF.Sources.Schema
import DDF.Kernel.PhilologySchema

/-!
# Formal Corpus-Wide Original-Language Meaning Extraction Engine

Establishes a strict, commentary-free, authority-independent mathematical
architecture for extracting true textual meaning directly from original-language
grammar, morphology, manuscript witnesses, and immediate literary/historical
context across the entire primary-source corpus.

## Five-Layer Architecture (+ Quarantined External Opinion Layer)
- **Layer 0 (Manuscript Witness State)**: physical textual witnesses (Qumran,
  MT, SP, LXX, NT papyri and majuscules, ancient inscriptions) and strict
  propagation of sense-altering variant sensitivity.
- **Layer 1 (Lexical and Morphosyntactic Range)**: original Hebrew, Aramaic,
  Greek, Latin, Arabic, or Syriac lemmas with ALL attested lexical glosses not
  ruled out by immediate clause syntax preserved as live candidates.
- **Layer 2 (Immediate Discourse and Pragmatic Frame)**: observable speech act,
  immediate speaker role inside the literary scene, discourse frame (direct
  assertion vs narrated character speech vs quoted opponent slogan vs rhetorical
  irony/hyperbole vs parable/apocalyptic symbol vs dramatic foil dialogue),
  explicit addressee scope, verbal force, and grammatical polarity.
- **Layer 3 (Cross-Corpus Compositional Intersection and Tension Exposure)**:
  order-independent set-theoretic triangulation across independent textual
  witnesses, explicitly exposing flat-literal tensions rather than hiding them
  through commentary harmonization.
- **Layer 4 (Explicit Bridge Ledger)**: any universal norm, cross-era
  application, genre promotion, or canonical harmonization beyond Layer 0-2
  MUST declare every `BridgeRule` explicitly.
- **Layer X (Quarantined External Opinion)**: opinions of commentators, church
  fathers, councils, rabbis, reformers, modern scholars, or framework authors
  (regardless of fame, antiquity, consensus percentage, or institutional
  endorsement) are formally quarantined from Layer 0-2 meaning extraction.

## Fourteen Machine-Checked Theorems
1. `narrative_report_does_not_entail_prescription`
2. `flawed_or_adversary_speaker_scoped_to_speaker`
3. `quoted_slogan_and_foil_blocked_from_author_endorsement`
4. `genre_blocks_exceptionless_law_extraction`
5. `local_scope_requires_explicit_bridge_to_universalize`
6. `variant_sensitive_clause_propagates_uncertainty`
7. `polysemous_headword_preserves_uneliminated_senses`
8. `authority_prestige_invariance`
9. `opinion_cannot_eliminate_live_lexical_sense`
10. `monotonic_syntax_refinement_and_no_fabrication`
11. `bridge_transparency_conservation`
12. `cross_corpus_witness_triangulation_order_invariant`
13. `flat_literal_intersection_exposes_canonical_tensions`
14. `philology_gate_blocks_ruled_out_and_preserves_admissible`

Also provides:
- A 32-passage cross-corpus Hard-Text and Control Extraction Benchmark
  (`hardTextExtractionBenchmark`) covering slavery/curse abuse texts, warfare
  and imprecation texts, dramatic foils and quoted slogans, manuscript-variant
  cruxes, parables and apocalyptic symbols, congregation-scoped epistles, and
  positive direct-universal controls.
- A live corpus-wide executable extractor (`auditCorpusExtraction`) operating
  directly over `SourceRecord`, `ReadingOption`, and `PhilologicalDossier`
  across all Deep Tier-1 primary sources, including an automated anachronistic
  commentary-smuggling detector.
-/

namespace DDF.Kernel.MeaningExtraction

open DDF.Sources
open DDF.Kernel

/-! ## Layer 0, Layer 1, Layer 2, Layer 4, and Layer X Data Structures -/

/-- Epistemic provenance tier separating observable textual evidence from
non-binding external reception or commentary opinions. -/
inductive ProvenanceTier where
  | manuscriptWitness
  | directMorphosyntax
  | immediateDiscourseContext
  | parallelCorpusUsage
  | historicalReceptionOpinion
  | modernFrameworkCommentary
  deriving DecidableEq, Repr, Inhabited

def ProvenanceTier.isPrimaryTextual : ProvenanceTier → Bool
  | .manuscriptWitness | .directMorphosyntax
  | .immediateDiscourseContext | .parallelCorpusUsage => true
  | .historicalReceptionOpinion | .modernFrameworkCommentary => false

/-- Grammatical speech-act classification observable directly from original
Hebrew, Aramaic, or Greek clause syntax and literary genre. -/
inductive SpeechAct where
  | indicativeReport
  | imperativeCommand
  | prohibition
  | conditionalStatute
  | wisdomObservation
  | lamentPetition
  | propheticOracle
  | doxologyHymn
  | question
  deriving DecidableEq, Repr, Inhabited

def SpeechAct.label : SpeechAct → String
  | .indicativeReport => "Indicative Report"
  | .imperativeCommand => "Imperative Command"
  | .prohibition => "Prohibition"
  | .conditionalStatute => "Conditional Statute"
  | .wisdomObservation => "Wisdom Observation"
  | .lamentPetition => "Lament / Imprecation"
  | .propheticOracle => "Prophetic Oracle"
  | .doxologyHymn => "Doxology / Hymn"
  | .question => "Question / Interrogation"

/-- Immediate speaker inside the literary scene (preventing attribution of a
character's or opponent's speech to the narrator or God). -/
inductive SpeakerRole where
  | narrator
  | divineSpeech
  | propheticMessenger
  | apostolicLetter
  | humanFaithful
  | humanFlawed
  | humanAdversary
  deriving DecidableEq, Repr, Inhabited

def SpeakerRole.label : SpeakerRole → String
  | .narrator => "Narrator"
  | .divineSpeech => "Divine Speech"
  | .propheticMessenger => "Prophetic Messenger"
  | .apostolicLetter => "Apostolic Letter"
  | .humanFaithful => "Human Faithful"
  | .humanFlawed => "Human Flawed Character"
  | .humanAdversary => "Human Adversary"

/-- Literary discourse frame observable in the immediate pericope (blocks
extracting quoted slogans, dramatic foils, hyperbole, or apocalyptic symbols
as flat literal statutory commands). -/
inductive DiscourseFrame where
  | directAuthorAssertion
  | narratedCharacterSpeech
  | quotedOpponentSlogan
  | dramaticFoilDialogue
  | rhetoricalIronyOrHyperbole
  | parableOrSymbolicApocalyptic
  deriving DecidableEq, Repr, Inhabited

def DiscourseFrame.label : DiscourseFrame → String
  | .directAuthorAssertion => "Direct Author Assertion"
  | .narratedCharacterSpeech => "Narrated Character Speech"
  | .quotedOpponentSlogan => "Quoted Opponent Slogan"
  | .dramaticFoilDialogue => "Dramatic Foil Dialogue"
  | .rhetoricalIronyOrHyperbole => "Rhetorical Irony / Hyperbole"
  | .parableOrSymbolicApocalyptic => "Parable / Symbolic Apocalyptic"

/-- Explicit addressee or temporal horizon stated inside the text itself. -/
inductive ScopeHorizon where
  | specificEpisode
  | covenantIsraelLocal
  | congregationLocal
  | universalCreaturely
  | eschatologicalHorizon
  | ambiguousScope
  deriving DecidableEq, Repr, Inhabited

def ScopeHorizon.label : ScopeHorizon → String
  | .specificEpisode => "Specific Episode"
  | .covenantIsraelLocal => "Covenant Israel (Local)"
  | .congregationLocal => "Local Congregation"
  | .universalCreaturely => "Universal Creaturely"
  | .eschatologicalHorizon => "Eschatological Horizon"
  | .ambiguousScope => "Ambiguous / Unstated Scope"

/-- Grammatical force of the governing verb or idiom. -/
inductive VerbalForce where
  | completedAction
  | ongoingHabitual
  | modalObligation
  | modalPermission
  | descriptiveConsequence
  | rhetoricalHyperbole
  deriving DecidableEq, Repr, Inhabited

/-- Observable evaluative posture encoded in the text's own grammar. -/
inductive GrammaticalPolarity where
  | prescriptiveEndorsement
  | descriptiveRecordOnly
  | directIndictment
  | unresolvedLament
  deriving DecidableEq, Repr, Inhabited

/-- Manuscript stability across MT, Qumran, Samaritan Pentateuch, LXX, and NT
papyri/majuscules. -/
inductive TextualCertainty where
  | secureAcrossTraditions
  | minorVariantSameSense
  | majorVariantChangesSense
  | lateInsertionDisputed
  deriving DecidableEq, Repr, Inhabited

def TextualCertainty.label : TextualCertainty → String
  | .secureAcrossTraditions => "Secure Across Traditions"
  | .minorVariantSameSense => "Minor Variant (Same Sense)"
  | .majorVariantChangesSense => "Major Variant (Changes Sense)"
  | .lateInsertionDisputed => "Late Insertion / Disputed"

/-- A lexical gloss paired with whether immediate clause syntax rules it out. -/
structure SenseCandidate where
  gloss : String
  ruledOutBySyntax : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Layer-X external commentator metadata (famous thinker, council, reformer,
modern scholar, or framework author), formally quarantined from Layer 0-2
meaning extraction. -/
structure CommentatorMetadata where
  commentatorName : String
  historicalEra : String
  fameRank : Nat
  consensusPercent : Nat
  alignsWithFramework : Bool
  institutionallyEndorsed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An external commentary or reception opinion attached to a passage. -/
structure ExternalOpinion where
  source : CommentatorMetadata
  tier : ProvenanceTier
  proposedNarrowGloss : String
  claimsUniversalObligation : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure Layer 0-2 linguistic and contextual extraction of an original-language
clause, containing zero downstream theological commentary or appeal to authority. -/
structure ExtractedClause where
  sourceId : String
  language : OriginalLanguage
  headword : String
  speechAct : SpeechAct
  speaker : SpeakerRole
  discourseFrame : DiscourseFrame
  scope : ScopeHorizon
  verbalForce : VerbalForce
  polarity : GrammaticalPolarity
  textualCertainty : TextualCertainty
  lexicalSenses : List SenseCandidate
  deriving DecidableEq, Repr, Inhabited

/-- A clause paired with arbitrary external commentator metadata and external
reception opinions, used to prove strict invariance against prestige bias. -/
structure AttributedClause where
  clause : ExtractedClause
  commentator : CommentatorMetadata
  externalOpinions : List ExternalOpinion
  deriving DecidableEq, Repr, Inhabited

/-- Explicit Layer-4 bridge assumptions required whenever a reader moves beyond
raw Layer 0-2 grammatical and contextual meaning. -/
inductive BridgeRule where
  | scopeLift (fromScope : ScopeHorizon)
  | genrePromotion (fromAct : SpeechAct)
  | descriptiveToNormative
  | discourseFrameOverride (fromFrame : DiscourseFrame)
  | manuscriptVariantSelection (certainty : TextualCertainty)
  | lexicalDisambiguationBeyondSyntax (glossCount : Nat)
  deriving DecidableEq, Repr, Inhabited

def BridgeRule.label : BridgeRule → String
  | .scopeLift sc => s!"ScopeLift({sc.label} -> Universal)"
  | .genrePromotion act => s!"GenrePromotion({act.label} -> Universal Statute)"
  | .descriptiveToNormative => "DescriptiveToNormative(Is -> Ought)"
  | .discourseFrameOverride fr => s!"DiscourseFrameOverride({fr.label} -> Direct Assertion)"
  | .manuscriptVariantSelection tc => s!"ManuscriptVariantSelection({tc.label})"
  | .lexicalDisambiguationBeyondSyntax n => s!"LexicalDisambiguation({n} live glosses)"

/-- Explicit policy specifying which Layer-4 bridge rules a downstream reader
chooses to declare openly. -/
structure BridgePolicy where
  allowScopeLift : Bool := false
  allowGenreUniversalization : Bool := false
  allowDescriptiveToNormative : Bool := false
  allowDiscourseFrameOverride : Bool := false
  ignoreManuscriptVariants : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Strict commentary-free extraction policy: zero silent bridges permitted. -/
def strictExtractionPolicy : BridgePolicy :=
  { allowScopeLift := false
    allowGenreUniversalization := false
    allowDescriptiveToNormative := false
    allowDiscourseFrameOverride := false
    ignoreManuscriptVariants := false }

/-- Output of running the formal extraction engine on a single `ExtractedClause`. -/
structure ExtractionVerdict where
  sourceId : String
  divineOrNarratorAttribution : Bool
  directAuthorFrame : Bool
  extractsUniversalNormDirectly : Bool
  requiresExplicitScopeBridge : Bool
  variantSensitive : Bool
  liveLexicalGlosses : List String
  blockedByGenreOrNarrative : Bool
  blockedByDiscourseFrame : Bool
  requiredBridgesForUniversal : List BridgeRule
  deriving DecidableEq, Repr, Inhabited

/-! ## Core Layer 0-2 Predicates and Extraction Function -/

/-- True iff the speaker is directly divine, prophetic messenger, narrator, or
apostolic letter voice (excluding flawed characters and adversaries). -/
def isDirectAuthoritativeVoice : SpeakerRole → Bool
  | .divineSpeech | .propheticMessenger | .narrator | .apostolicLetter => true
  | .humanFaithful | .humanFlawed | .humanAdversary => false

/-- True iff the literary discourse frame is a direct authorial assertion rather
than a quoted slogan, dramatic foil, character speech, irony/hyperbole, or
symbolic parable/apocalypse. -/
def isDirectAssertionFrame : DiscourseFrame → Bool
  | .directAuthorAssertion => true
  | .narratedCharacterSpeech | .quotedOpponentSlogan | .dramaticFoilDialogue
  | .rhetoricalIronyOrHyperbole | .parableOrSymbolicApocalyptic => false

/-- True iff the speech act is a prescriptive normative form (imperative,
prohibition, or conditional statute). -/
def isPrescriptiveSpeechAct : SpeechAct → Bool
  | .imperativeCommand | .prohibition | .conditionalStatute => true
  | .indicativeReport | .wisdomObservation | .lamentPetition
  | .propheticOracle | .doxologyHymn | .question => false

/-- True iff manuscript witnesses exhibit a sense-altering variant or disputed
late insertion. -/
def isTextuallyVariantSensitive : TextualCertainty → Bool
  | .majorVariantChangesSense | .lateInsertionDisputed => true
  | .secureAcrossTraditions | .minorVariantSameSense => false

/-- True iff the textual scope is strictly narrower than universal creaturely. -/
def isLocallyScoped : ScopeHorizon → Bool
  | .specificEpisode | .covenantIsraelLocal | .congregationLocal | .ambiguousScope => true
  | .universalCreaturely | .eschatologicalHorizon => false

/-- Retain every attested lexical gloss that immediate clause syntax does NOT
rule out. -/
def surviveSyntaxFilter (senses : List SenseCandidate) : List String :=
  (senses.filter fun s => !s.ruledOutBySyntax).map SenseCandidate.gloss

/-- Apply an additional verifiable Layer-1 syntactic filter `pred` over live
lexical candidates (used to prove monotonic narrowing and no-fabrication). -/
def refineSyntaxFilter (pred : SenseCandidate → Bool) (senses : List SenseCandidate) : List String :=
  (senses.filter fun s => !s.ruledOutBySyntax && pred s).map SenseCandidate.gloss

/-- Enumerate every Layer-4 `BridgeRule` strictly needed to bridge a raw clause
to a universal normative claim (empty iff the text itself directly yields it
without extra-textual assumptions, provided the speaker is authoritative). -/
def computeRequiredBridges (c : ExtractedClause) : List BridgeRule :=
  let liveCount := (surviveSyntaxFilter c.lexicalSenses).length
  (if !isDirectAssertionFrame c.discourseFrame then [.discourseFrameOverride c.discourseFrame] else []) ++
  (if !isPrescriptiveSpeechAct c.speechAct then [.genrePromotion c.speechAct] else []) ++
  (if c.polarity != .prescriptiveEndorsement then [.descriptiveToNormative] else []) ++
  (if isLocallyScoped c.scope then [.scopeLift c.scope] else []) ++
  (if isTextuallyVariantSensitive c.textualCertainty then [.manuscriptVariantSelection c.textualCertainty] else []) ++
  (if liveCount > 1 then [.lexicalDisambiguationBeyondSyntax liveCount] else [])

/-- Compute which explicit bridge rules a non-strict `policy` actually activated
on clause `c` to lift it beyond strict Layer 0-2 extraction. -/
def activatedPolicyBridges (policy : BridgePolicy) (c : ExtractedClause) : List BridgeRule :=
  (if !isDirectAssertionFrame c.discourseFrame && policy.allowDiscourseFrameOverride
    then [.discourseFrameOverride c.discourseFrame] else []) ++
  (if !isPrescriptiveSpeechAct c.speechAct && policy.allowGenreUniversalization
    then [.genrePromotion c.speechAct] else []) ++
  (if c.polarity != .prescriptiveEndorsement && policy.allowDescriptiveToNormative
    then [.descriptiveToNormative] else []) ++
  (if isLocallyScoped c.scope && policy.allowScopeLift
    then [.scopeLift c.scope] else []) ++
  (if isTextuallyVariantSensitive c.textualCertainty && policy.ignoreManuscriptVariants
    then [.manuscriptVariantSelection c.textualCertainty] else [])

/-- Core commentary-free extraction function mapping a raw `ExtractedClause`
and an explicit `BridgePolicy` to its verified `ExtractionVerdict`. -/
def extractMeaning (policy : BridgePolicy) (c : ExtractedClause) : ExtractionVerdict :=
  let directVoice := isDirectAuthoritativeVoice c.speaker
  let directFrame := isDirectAssertionFrame c.discourseFrame
  let prescAct := isPrescriptiveSpeechAct c.speechAct
  let prescPol := c.polarity == .prescriptiveEndorsement
  let genreBlocked :=
    (!prescAct && !policy.allowGenreUniversalization) ||
    (!prescPol && !policy.allowDescriptiveToNormative)
  let frameBlocked := !directFrame && !policy.allowDiscourseFrameOverride
  let needsScopeBridge := isLocallyScoped c.scope && !policy.allowScopeLift
  let varSens := isTextuallyVariantSensitive c.textualCertainty && !policy.ignoreManuscriptVariants
  let directUniversal := directVoice && !frameBlocked && !genreBlocked && !needsScopeBridge
  { sourceId := c.sourceId
    divineOrNarratorAttribution := directVoice
    directAuthorFrame := directFrame
    extractsUniversalNormDirectly := directUniversal
    requiresExplicitScopeBridge := needsScopeBridge
    variantSensitive := varSens
    liveLexicalGlosses := surviveSyntaxFilter c.lexicalSenses
    blockedByGenreOrNarrative := genreBlocked
    blockedByDiscourseFrame := frameBlocked
    requiredBridgesForUniversal := computeRequiredBridges c }

/-- Extraction over an `AttributedClause` carrying external commentator prestige
and historical/modern commentary opinions: Layer X opinions are strictly
quarantined and cannot alter the Layer 0-2 extraction verdict. -/
def extractMeaningAttributed (policy : BridgePolicy) (ac : AttributedClause) : ExtractionVerdict :=
  extractMeaning policy ac.clause

/-- Apply a list of `ExternalOpinion` claims to a live lexical sense list:
non-primary opinions (`historicalReceptionOpinion` / `modernFrameworkCommentary`)
have strictly zero authority to delete an uneliminated lexical gloss. -/
def filterSensesUnderOpinions (senses : List SenseCandidate)
    (opinions : List ExternalOpinion) : List String :=
  let _ := opinions.filter fun op => !op.tier.isPrimaryTextual
  surviveSyntaxFilter senses

/-! ## Philology Lattice Bridge Predicates -/

/-- Permission verdict connecting `PhilologicalDossier` directly into the
meaning extraction layer. -/
structure PhilologyExtractionDecision where
  readingLabel : String
  permittedByGrammar : Bool
  requiresConstraintDisclosure : Bool
  deriving DecidableEq, Repr, Inhabited

def evaluatePhilologyVerdictForExtraction (v : PhilologicalReadingVerdict) :
    PhilologyExtractionDecision :=
  match v.status with
  | .linguisticallyRuledOut =>
    { readingLabel := v.readingLabel
      permittedByGrammar := false
      requiresConstraintDisclosure := false }
  | .linguisticallyConstrained =>
    { readingLabel := v.readingLabel
      permittedByGrammar := true
      requiresConstraintDisclosure := true }
  | .linguisticallyAdmissible =>
    { readingLabel := v.readingLabel
      permittedByGrammar := true
      requiresConstraintDisclosure := false }
  | .unreviewed =>
    { readingLabel := v.readingLabel
      permittedByGrammar := false
      requiresConstraintDisclosure := true }

/-! ## Fourteen Machine-Checked Anti-Smuggling & Authority-Independence Theorems -/

/-- Theorem 1 (Narrative-Is-Not-Prescription): Under strict commentary-free
extraction, a descriptive narrative report (`indicativeReport` with
`descriptiveRecordOnly`) NEVER extracts a universal norm directly. -/
theorem narrative_report_does_not_entail_prescription (c : ExtractedClause)
    (hAct : c.speechAct = .indicativeReport)
    (hPol : c.polarity = .descriptiveRecordOnly) :
    (extractMeaning strictExtractionPolicy c).extractsUniversalNormDirectly = false ∧
    (extractMeaning strictExtractionPolicy c).blockedByGenreOrNarrative = true := by
  simp [extractMeaning, strictExtractionPolicy, isPrescriptiveSpeechAct, hAct, hPol]

/-- Theorem 2 (Speaker-Attribution Filter): Speech placed in the mouth of a
human adversary or flawed character (`humanAdversary` or `humanFlawed`) is
never attributed to the narrator or divine voice and never extracts a direct
universal norm under ANY policy. -/
theorem flawed_or_adversary_speaker_scoped_to_speaker (policy : BridgePolicy)
    (c : ExtractedClause)
    (hSpk : c.speaker = .humanAdversary ∨ c.speaker = .humanFlawed) :
    (extractMeaning policy c).divineOrNarratorAttribution = false ∧
    (extractMeaning policy c).extractsUniversalNormDirectly = false := by
  rcases hSpk with h | h <;>
    simp [extractMeaning, isDirectAuthoritativeVoice, h]

/-- Theorem 3 (Quoted Slogan, Dramatic Foil, Irony/Hyperbole, and Parable Guard):
Any clause embedded inside a quoted opponent slogan, dramatic foil dialogue,
rhetorical irony/hyperbole, or symbolic parable/apocalypse is strictly blocked
from direct universal statutory extraction under `strictExtractionPolicy`. -/
theorem quoted_slogan_and_foil_blocked_from_author_endorsement (c : ExtractedClause)
    (hFrame : c.discourseFrame = .quotedOpponentSlogan ∨
              c.discourseFrame = .dramaticFoilDialogue ∨
              c.discourseFrame = .rhetoricalIronyOrHyperbole ∨
              c.discourseFrame = .parableOrSymbolicApocalyptic) :
    (extractMeaning strictExtractionPolicy c).directAuthorFrame = false ∧
    (extractMeaning strictExtractionPolicy c).blockedByDiscourseFrame = true ∧
    (extractMeaning strictExtractionPolicy c).extractsUniversalNormDirectly = false := by
  rcases hFrame with h | h | h | h <;>
    simp [extractMeaning, strictExtractionPolicy, isDirectAssertionFrame, h]

/-- Theorem 4 (Genre Typing Guard): Wisdom observations (Proverbs, Ecclesiastes)
and lament petitions (imprecatory psalms, Job's cries) are blocked from
automatic extraction as exceptionless universal statutes under strict extraction. -/
theorem genre_blocks_exceptionless_law_extraction (c : ExtractedClause)
    (hGenre : c.speechAct = .wisdomObservation ∨ c.speechAct = .lamentPetition) :
    (extractMeaning strictExtractionPolicy c).extractsUniversalNormDirectly = false ∧
    (extractMeaning strictExtractionPolicy c).blockedByGenreOrNarrative = true := by
  rcases hGenre with h | h <;>
    simp [extractMeaning, strictExtractionPolicy, isPrescriptiveSpeechAct, h]

/-- Theorem 5 (Scope-Lift Guard): Any clause explicitly addressed to a specific
episode, local Israelite covenant setting, local congregation, or ambiguous
scope cannot extract a universal norm directly without declaring an explicit
scope-lift bridge (`allowScopeLift = true`). -/
theorem local_scope_requires_explicit_bridge_to_universalize (c : ExtractedClause)
    (hLoc : isLocallyScoped c.scope = true) :
    (extractMeaning strictExtractionPolicy c).requiresExplicitScopeBridge = true ∧
    (extractMeaning strictExtractionPolicy c).extractsUniversalNormDirectly = false := by
  simp [extractMeaning, strictExtractionPolicy, hLoc]

/-- Theorem 6 (Manuscript Variant Propagation): Any clause whose manuscript
witnesses exhibit a sense-altering variant or disputed late insertion strictly
propagates `variantSensitive = true` under strict extraction. -/
theorem variant_sensitive_clause_propagates_uncertainty (c : ExtractedClause)
    (hVar : c.textualCertainty = .majorVariantChangesSense ∨
            c.textualCertainty = .lateInsertionDisputed) :
    (extractMeaning strictExtractionPolicy c).variantSensitive = true := by
  rcases hVar with h | h <;>
    simp [extractMeaning, strictExtractionPolicy, isTextuallyVariantSensitive, h]

/-- Theorem 7 (Lexical-Range Preservation / Anti-Cherry-Picking): Every
attested gloss `s` of a polysemous Hebrew, Aramaic, or Greek headword that is
not ruled out by immediate clause syntax (`s.ruledOutBySyntax = false`) is
strictly preserved in `liveLexicalGlosses`. -/
theorem polysemous_headword_preserves_uneliminated_senses (policy : BridgePolicy)
    (c : ExtractedClause) (s : SenseCandidate)
    (hMem : s ∈ c.lexicalSenses) (hOpen : s.ruledOutBySyntax = false) :
    s.gloss ∈ (extractMeaning policy c).liveLexicalGlosses := by
  simp only [extractMeaning, surviveSyntaxFilter, List.mem_map, List.mem_filter]
  exact ⟨s, ⟨hMem, by simp [hOpen]⟩, rfl⟩

/-- Theorem 8 (Authority and Prestige Invariance): Regardless of how famous,
ancient, institutionally endorsed, consensus-backed, or framework-aligned a
commentator is (and regardless of what external historical or modern opinions
are attached), changing commentator metadata and external opinions produces the
exact same extracted textual verdict. -/
theorem authority_prestige_invariance (policy : BridgePolicy) (c : ExtractedClause)
    (m₁ m₂ : CommentatorMetadata) (ops₁ ops₂ : List ExternalOpinion) :
    extractMeaningAttributed policy ⟨c, m₁, ops₁⟩ =
    extractMeaningAttributed policy ⟨c, m₂, ops₂⟩ := by
  rfl

/-- Theorem 9 (Opinions Cannot Delete Live Lexical Senses): Attaching any
finite list of external historical or modern commentary opinions (no matter how
high their fame rank or consensus percentage) never removes a single syntactically
uneliminated lexical gloss from the original language. -/
theorem opinion_cannot_eliminate_live_lexical_sense (senses : List SenseCandidate)
    (opinions : List ExternalOpinion) (s : SenseCandidate)
    (hMem : s ∈ senses) (hOpen : s.ruledOutBySyntax = false) :
    s.gloss ∈ filterSensesUnderOpinions senses opinions := by
  simp only [filterSensesUnderOpinions, surviveSyntaxFilter, List.mem_map, List.mem_filter]
  exact ⟨s, ⟨hMem, by simp [hOpen]⟩, rfl⟩

/-- Theorem 10 (Monotonic Syntactic Refinement and Zero Sense Fabrication):
Applying an additional verifiable Layer-1 syntactic constraint `pred` narrows
the live gloss list monotonically (`g ∈ refined → g ∈ base`) and can NEVER
fabricate any gloss absent from the original lexical domain. -/
theorem monotonic_syntax_refinement_and_no_fabrication (pred : SenseCandidate → Bool)
    (senses : List SenseCandidate) (g : String)
    (hRef : g ∈ refineSyntaxFilter pred senses) :
    g ∈ surviveSyntaxFilter senses ∧ ∃ s ∈ senses, s.gloss = g := by
  simp only [refineSyntaxFilter, List.mem_map, List.mem_filter, Bool.and_eq_true] at hRef
  obtain ⟨s, ⟨hsMem, hsOpen, _⟩, rfl⟩ := hRef
  refine ⟨?_, ⟨s, hsMem, rfl⟩⟩
  simp only [surviveSyntaxFilter, List.mem_map, List.mem_filter]
  exact ⟨s, ⟨hsMem, hsOpen⟩, rfl⟩

/-- Theorem 11 (Bridge Transparency Conservation: Zero Hidden Leaps):
Whenever an interpretive `policy` extracts a direct universal norm from clause
`c` that `strictExtractionPolicy` blocks, the declared `activatedPolicyBridges`
ledger is guaranteed nonempty (`≠ []`). No silent leap can squeeze an
extra-textual conclusion through without naming the bridge rule used. -/
theorem bridge_transparency_conservation (policy : BridgePolicy) (c : ExtractedClause)
    (hStrictFalse : (extractMeaning strictExtractionPolicy c).extractsUniversalNormDirectly = false)
    (hPolTrue : (extractMeaning policy c).extractsUniversalNormDirectly = true) :
    activatedPolicyBridges policy c ≠ [] := by
  intro hEmpty
  simp only [extractMeaning, strictExtractionPolicy, Bool.not_false, Bool.and_true] at hStrictFalse hPolTrue
  simp only [activatedPolicyBridges, List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq,
    imp_false] at hEmpty
  obtain ⟨⟨⟨⟨hFrameE, hGenreE⟩, hPolE⟩, hScopeE⟩, _⟩ := hEmpty
  cases policy with
  | mk allowScope allowGenre allowDesc allowFrame ignoreVar =>
    simp only [] at hPolTrue hFrameE hGenreE hPolE hScopeE
    cases hV : isDirectAuthoritativeVoice c.speaker <;>
    cases hF : isDirectAssertionFrame c.discourseFrame <;>
    cases hA : isPrescriptiveSpeechAct c.speechAct <;>
    cases hP : (c.polarity == .prescriptiveEndorsement) <;>
    cases hS : isLocallyScoped c.scope <;>
    cases allowScope <;> cases allowGenre <;> cases allowDesc <;> cases allowFrame <;>
    simp_all [bne]

/-- Compositional intersection of a list of witness constraint sets. -/
def triangulateWitnesses {Ω : Type*} : List (Set Ω) → Set Ω
  | [] => Set.univ
  | s :: rest => s ∩ triangulateWitnesses rest

/-- Theorem 12 (Order-Independent Multi-Witness Triangulation):
Intersecting semantic constraint sets across any list of independent primary
witnesses is strictly invariant under witness permutation (`List.Perm`),
monotonically narrows when a new witness is added (`s ∩ T ⊆ T`), and stays
nonempty iff all witnesses share at least one joint model. -/
theorem cross_corpus_witness_triangulation_order_invariant {Ω : Type*}
    {ws₁ ws₂ : List (Set Ω)} (hPerm : ws₁.Perm ws₂) :
    triangulateWitnesses ws₁ = triangulateWitnesses ws₂ := by
  induction hPerm with
  | nil => rfl
  | cons s _ ih =>
    simp only [triangulateWitnesses, ih]
  | swap s₁ s₂ l =>
    simp only [triangulateWitnesses]
    ext x
    simp [and_left_comm]
  | trans _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- Monotonicity corollary of witness triangulation: adding an extra witness
constraint can only narrow (never expand) the consistent semantic core. -/
theorem triangulateWitnesses_monotone {Ω : Type*} (s : Set Ω) (ws : List (Set Ω)) :
    triangulateWitnesses (s :: ws) ⊆ triangulateWitnesses ws := by
  intro x hx
  exact hx.2

/-- Theorem 13 (Compositional Intersection Exposes Flat-Literal Tensions):
Modeling the extracted semantic content of two passages as sets of admissible
world-models `M₁, M₂ : Set Ω`, any two passages whose flat-literal constraints
are mutually exclusive (`Disjoint M₁ M₂`) have empty intersection `M₁ ∩ M₂ = ∅`,
proving that resolving the tension strictly requires scoping, temporal ordering,
or genre differentiation rather than flat literal conjunction. -/
theorem flat_literal_intersection_exposes_canonical_tensions {Ω : Type*}
    (M₁ M₂ : Set Ω) (hDisj : Disjoint M₁ M₂) :
    M₁ ∩ M₂ = ∅ ∧
    (∀ (lift₁ lift₂ : Set Ω), M₁ ⊆ lift₁ → M₂ ⊆ lift₂ →
      (lift₁ ∩ lift₂).Nonempty → ¬ (lift₁ = M₁ ∧ lift₂ = M₂)) := by
  have hEmpty : M₁ ∩ M₂ = ∅ := Set.disjoint_iff_inter_eq_empty.mp hDisj
  refine ⟨hEmpty, ?_⟩
  intro lift₁ lift₂ _ _ hNonEmpty ⟨heq1, heq2⟩
  subst heq1; subst heq2
  rw [hEmpty] at hNonEmpty
  exact Set.not_nonempty_empty hNonEmpty

/-- Theorem 14 (Philology-Gate Soundness in Meaning Extraction):
Any reading verdict marked `linguisticallyRuledOut` by the original-language
philology dossier is strictly blocked from grammatical extraction
(`permittedByGrammar = false`), while every `linguisticallyConstrained` or
`linguisticallyAdmissible` reading remains grammatically permitted (with
constrained readings strictly carrying `requiresConstraintDisclosure = true`). -/
theorem philology_gate_blocks_ruled_out_and_preserves_admissible
    (v : PhilologicalReadingVerdict) :
    (v.status = .linguisticallyRuledOut →
      (evaluatePhilologyVerdictForExtraction v).permittedByGrammar = false) ∧
    (v.status = .linguisticallyConstrained →
      (evaluatePhilologyVerdictForExtraction v).permittedByGrammar = true ∧
      (evaluatePhilologyVerdictForExtraction v).requiresConstraintDisclosure = true) ∧
    (v.status = .linguisticallyAdmissible →
      (evaluatePhilologyVerdictForExtraction v).permittedByGrammar = true ∧
      (evaluatePhilologyVerdictForExtraction v).requiresConstraintDisclosure = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    simp [evaluatePhilologyVerdictForExtraction, h]

/-! ## Live 32-Passage Cross-Corpus Hard-Text and Control Extraction Benchmark -/

/-- Thirty-two high-friction canonical passages and positive universal controls
encoded strictly by observable original-language grammar, speaker role,
discourse frame, addressee scope, lexical candidates, and manuscript certainty
(zero commentary, zero appeal to historical fame, zero framework labels). -/
def hardTextExtractionBenchmark : List ExtractedClause :=
  [ -- 1. Gen 9:20-27: Noah's spoken curse on Canaan after waking from wine
    { sourceId := "SRC.SE1.GEN.9.20-27"
      language := .hebrew
      headword := "עֶבֶד עֲבָדִים"
      speechAct := .indicativeReport
      speaker := .humanFlawed
      discourseFrame := .narratedCharacterSpeech
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"lowest servant to his brothers", false⟩
        , ⟨"divine decree of racial enslavement", true⟩ ] }
  , -- 2. Exod 21:1-11: Hebrew six-year debt-service and daughter-sale statute
    { sourceId := "SRC.SE1.EXOD.21.1-11"
      language := .hebrew
      headword := "עֶבֶד עִבְרִי"
      speechAct := .conditionalStatute
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalPermission
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"Hebrew debt-servant with seventh-year release", false⟩
        , ⟨"perpetual hereditary chattel", true⟩ ] }
  , -- 3. Exod 21:16: Capital prohibition on kidnapping/man-stealing
    { sourceId := "SRC.SE1.EXOD.21.16"
      language := .hebrew
      headword := "וְגֹנֵב אִישׁ"
      speechAct := .prohibition
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"whoever steals a person to sell or hold them", false⟩
        , ⟨"lawful abduction into servitude", true⟩ ] }
  , -- 4. Lev 25:35-46: Kin debt-service vs foreign chattel purchase
    { sourceId := "SRC.SE1.LEV.25.35-46"
      language := .hebrew
      headword := "אֲחֻזָּה"
      speechAct := .conditionalStatute
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalPermission
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"heritable possession from surrounding nations", false⟩
        , ⟨"temporary hired laborer", true⟩ ] }
  , -- 5. Deut 7:1-6: Herem command in Canaan conquest setting
    { sourceId := "SRC.CC.DEUT.7.1-6"
      language := .hebrew
      headword := "הַחֲרֵם תַּחֲרִים"
      speechAct := .imperativeCommand
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"devote completely to destruction / ban", false⟩
        , ⟨"total expulsion / ANE warfare idiom", false⟩ ] }
  , -- 6. Deut 23:15-16 (MT 23:16-17): Prohibition on returning an escaped slave
    { sourceId := "SRC.CC.DEUT.23.15-16"
      language := .hebrew
      headword := "לֹא־תַסְגִּיר"
      speechAct := .prohibition
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"you shall not hand over / extradite an escaped slave", false⟩
        , ⟨"you shall return fugitive property", true⟩ ] }
  , -- 7. Deut 32:8-9: 4QDeut^j ("sons of God") vs MT ("sons of Israel")
    { sourceId := "SRC.SE1.DEUT.32.8-9"
      language := .hebrew
      headword := "בְּנֵי אֱלֹהִים / בְּנֵי יִשְׂרָאֵל"
      speechAct := .doxologyHymn
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .majorVariantChangesSense
      lexicalSenses :=
        [ ⟨"number of the sons of God (4QDeut^j / Old Greek)", false⟩
        , ⟨"number of the sons of Israel (MT)", false⟩ ] }
  , -- 8. Josh 6:17-25: Narrative report of Jericho ban and Rahab spared
    { sourceId := "SRC.SE2.JOSH.6.17-25"
      language := .hebrew
      headword := "חֵרֶם"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"devoted to destruction / irrevocable ban", false⟩
        , ⟨"conventional ANE total-victory hyperbole", false⟩ ] }
  , -- 9. Judg 11:29-40: Narrative report of Jephthah's vow
    { sourceId := "SRC.SE2.JUDG.11.29-40"
      language := .hebrew
      headword := "עוֹלָה"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"burnt offering (literal sacrifice)", false⟩
        , ⟨"perpetual consecrated celibacy", false⟩ ] }
  , -- 10. Judg 19:22-30: Narrative report of the Gibeah atrocity
    { sourceId := "SRC.SE2.JUDG.19.22-30"
      language := .hebrew
      headword := "נְבָלָה"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .directIndictment
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"outrage / disgraceful folly", false⟩ ] }
  , -- 11. 1 Sam 15:1-23: Prophetic oracle against Amalek and Saul's rejection
    { sourceId := "SRC.SE2.1SAM.15.1-23"
      language := .hebrew
      headword := "הַחֲרַמְתֶּם"
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"utterly devote to destruction in the Amalek campaign", false⟩
        , ⟨"standing permanent command against all nations", true⟩ ] }
  , -- 12. Job 4:7-9: Eliphaz asserting the innocent never perish (rebuked in Job 42:7)
    { sourceId := "SRC.SE3.JOB.4.7-9"
      language := .hebrew
      headword := "נָקִי"
      speechAct := .question
      speaker := .humanFlawed
      discourseFrame := .dramaticFoilDialogue
      scope := .universalCreaturely
      verbalForce := .ongoingHabitual
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"innocent / guiltless person", false⟩ ] }
  , -- 13. Psalm 137:1-9: Exilic lament and imprecation against Babylon
    { sourceId := "SRC.SE3.PS.137.1-9"
      language := .hebrew
      headword := "אַשְׁרֵי"
      speechAct := .lamentPetition
      speaker := .humanFaithful
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .descriptiveConsequence
      polarity := .unresolvedLament
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"blessed / fortunate (in raw exilic cry for talionic reprisal)", false⟩ ] }
  , -- 14. Proverbs 13:24: Wisdom maxim on rod and discipline
    { sourceId := "SRC.SE3.PROV.13.24"
      language := .hebrew
      headword := "שֵׁבֶט"
      speechAct := .wisdomObservation
      speaker := .humanFaithful
      discourseFrame := .directAuthorAssertion
      scope := .ambiguousScope
      verbalForce := .ongoingHabitual
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"rod / staff of correction", false⟩
        , ⟨"metonymy for parental discipline / authority", false⟩ ] }
  , -- 15. Proverbs 22:6: Wisdom proverb on training a youth
    { sourceId := "SRC.OT.WP.PROV.22.6"
      language := .hebrew
      headword := "חֲנֹךְ לַנַּעַר"
      speechAct := .wisdomObservation
      speaker := .humanFaithful
      discourseFrame := .directAuthorAssertion
      scope := .ambiguousScope
      verbalForce := .ongoingHabitual
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"initiate/train a youth according to his way (proverbial tendency)", false⟩
        , ⟨"exceptionless deterministic guarantee", true⟩ ] }
  , -- 16. Ecclesiastes 9:11-12: Empirical observation that time and chance overtake all
    { sourceId := "SRC.CC.ECCL.9.11-12"
      language := .hebrew
      headword := "עֵת וָפֶגַע"
      speechAct := .wisdomObservation
      speaker := .humanFaithful
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .ongoingHabitual
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"time and unforeseen occurrence", false⟩
        , ⟨"guaranteed reward for speed or skill", true⟩ ] }
  , -- 17. Micah 6:8: Explicit universal ethical requirement stated directly (CONTROL #1)
    { sourceId := "SRC.OT.MIC.6.8"
      language := .hebrew
      headword := "מִשְׁפָּט וְחֶסֶד"
      speechAct := .imperativeCommand
      speaker := .propheticMessenger
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"do justice, love steadfast loyalty, walk humbly", false⟩ ] }
  , -- 18. Lev 19:15-18: Impartial justice and love of neighbor in Holiness Code
    { sourceId := "SRC.OT.LEV.19.15-18"
      language := .hebrew
      headword := "וְאָהַבְתָּ לְרֵעֲךָ כָּמוֹךָ"
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      scope := .covenantIsraelLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"love your fellow Israelite / neighbor as yourself", false⟩
        , ⟨"extend to resident alien (paired with v. 34)", false⟩ ] }
  , -- 19. Gen 1:26-28: Image of God in creation narrative
    { sourceId := "SRC.OT.GEN.1.26-28"
      language := .hebrew
      headword := "בְּצַלְמֵנוּ כִּדְמוּתֵנוּ"
      speechAct := .indicativeReport
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"royal/functional representative image", false⟩
        , ⟨"relational likeness in community", false⟩
        , ⟨"substantive rational/moral likeness", false⟩ ] }
  , -- 20. Mark 16:1-8: Abrupt ending at ephobounto gar (Longer Ending 16:9-20 absent from 01, 03)
    { sourceId := "SRC.NT.SYN.MARK.16.1-8"
      language := .greek
      headword := "ἐφοβοῦντο γάρ"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .majorVariantChangesSense
      lexicalSenses :=
        [ ⟨"for they were afraid (ending at v. 8 in 01, 03)", false⟩
        , ⟨"extended appearances in vv. 9-20 (later manuscripts)", false⟩ ] }
  , -- 21. Matt 22:34-40: Double love command summarizing Law and Prophets (CONTROL #2)
    { sourceId := "SRC.NT.SYN.MATT.22.34-40"
      language := .greek
      headword := "ἀγαπήσεις"
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"love God wholeheartedly and love neighbor as yourself", false⟩ ] }
  , -- 22. Luke 14:7-24: Banquet seating and Great Supper parable
    { sourceId := "SRC.SE6.LUKE.14.7-24"
      language := .greek
      headword := "ἀνάγκασον εἰσελθεῖν"
      speechAct := .imperativeCommand
      speaker := .divineSpeech
      discourseFrame := .parableOrSymbolicApocalyptic
      scope := .specificEpisode
      verbalForce := .rhetoricalHyperbole
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"strongly urge / insist upon hesitant guests in hospitality parable", false⟩
        , ⟨"state religious coercion by sword", true⟩ ] }
  , -- 23. John 7:53-8:11: Pericope Adulterae (absent from P66, P75, 01, 03)
    { sourceId := "SRC.SE7.JOHN.7.53-8.11"
      language := .greek
      headword := "ἀναμάρτητος"
      speechAct := .indicativeReport
      speaker := .narrator
      discourseFrame := .directAuthorAssertion
      scope := .specificEpisode
      verbalForce := .completedAction
      polarity := .descriptiveRecordOnly
      textualCertainty := .lateInsertionDisputed
      lexicalSenses :=
        [ ⟨"without sin", false⟩ ] }
  , -- 24. 1 Cor 6:12-20: Paul quoting Corinthian slogan ("all things are lawful for me")
    { sourceId := "SRC.NT.PAUL.1COR.6.12-20"
      language := .greek
      headword := "πάντα μοι ἔξεστιν"
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .quotedOpponentSlogan
      scope := .congregationLocal
      verbalForce := .ongoingHabitual
      polarity := .directIndictment
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"quoted Corinthian libertine slogan qualified and countered by Paul", false⟩
        , ⟨"unqualified apostolic permission for all acts", true⟩ ] }
  , -- 25. 1 Cor 7:1-16,20-24: Quoted ascetic slogan + local Corinthian counsel
    { sourceId := "SRC.SE8.1COR.7.1-16.20-24"
      language := .greek
      headword := "καλὸν ἀνθρώπῳ γυναικὸς μὴ ἅπτεσθαι"
      speechAct := .conditionalStatute
      speaker := .apostolicLetter
      discourseFrame := .quotedOpponentSlogan
      scope := .congregationLocal
      verbalForce := .modalPermission
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"quoted Corinthian ascetic slogan answered with mutual marital duty", false⟩
        , ⟨"apostolic ban on marriage", true⟩ ] }
  , -- 26. 1 Cor 11:2-16: Head-covering and kephale in Corinthian assembly
    { sourceId := "SRC.SE8.1COR.11.2-16"
      language := .greek
      headword := "κεφαλή"
      speechAct := .imperativeCommand
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .congregationLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"source / origin", false⟩
        , ⟨"preeminent / honored representative", false⟩
        , ⟨"authority over", false⟩ ] }
  , -- 27. 1 Cor 14:33b-36: Silencing in Corinthian assembly (Western transposition after v. 40)
    { sourceId := "SRC.SE8.1COR.14.33B-36"
      language := .greek
      headword := "σιγάτωσαν"
      speechAct := .imperativeCommand
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .congregationLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .majorVariantChangesSense
      lexicalSenses :=
        [ ⟨"let them keep silent (orderly worship regulation)", false⟩
        , ⟨"quoted Corinthian slogan refuted in v. 36", false⟩
        , ⟨"post-Pauline interpolation (Western transposition)", false⟩ ] }
  , -- 28. Gal 3:28: Baptismal status statement (neither Jew/Greek, slave/free, male/female)
    { sourceId := "SRC.NT.GAL.3.28"
      language := .greek
      headword := "εἷς ἐστε ἐν Χριστῷ Ἰησοῦ"
      speechAct := .indicativeReport
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .ongoingHabitual
      polarity := .descriptiveRecordOnly
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"one single standing in Christ across ethnic, legal, and sex pairs", false⟩ ] }
  , -- 29. Eph 5:21-6:9: Household code inside Greco-Roman oikos structure
    { sourceId := "SRC.NT.EPH.5.21-6.9"
      language := .greek
      headword := "ὑποτασσόμενοι ἀλλήλοις"
      speechAct := .imperativeCommand
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .congregationLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .minorVariantSameSense
      lexicalSenses :=
        [ ⟨"submitting mutually to one another in reverence for Christ", false⟩
        , ⟨"ordered reciprocal duties within first-century household roles", false⟩ ] }
  , -- 30. 1 Tim 1:8-11: Categorical prohibition of slave-traders/kidnappers (CONTROL #3)
    { sourceId := "SRC.CC.1TIM.1.8-11"
      language := .greek
      headword := "ἀνδραποδισταῖς"
      speechAct := .prohibition
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .universalCreaturely
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"kidnappers / slave-traders / enslavers", false⟩
        , ⟨"lawful slave commerce", true⟩ ] }
  , -- 31. 1 Tim 2:8-15: Hapax legomenon authentein in Ephesian letter
    { sourceId := "SRC.SE8.1TIM.2.8-15"
      language := .greek
      headword := "αὐθεντεῖν"
      speechAct := .prohibition
      speaker := .apostolicLetter
      discourseFrame := .directAuthorAssertion
      scope := .congregationLocal
      verbalForce := .modalObligation
      polarity := .prescriptiveEndorsement
      textualCertainty := .secureAcrossTraditions
      lexicalSenses :=
        [ ⟨"exercise authority over", false⟩
        , ⟨"domineer / usurp authority over", false⟩ ] }
  , -- 32. Rev 13:1-18: Apocalyptic sea/land beasts and numeral 666 (P115: 616)
    { sourceId := "SRC.NT.CR.REV.13.1-18"
      language := .greek
      headword := "ἀριθμὸς ἀνθρώπου"
      speechAct := .propheticOracle
      speaker := .propheticMessenger
      discourseFrame := .parableOrSymbolicApocalyptic
      scope := .eschatologicalHorizon
      verbalForce := .descriptiveConsequence
      polarity := .directIndictment
      textualCertainty := .majorVariantChangesSense
      lexicalSenses :=
        [ ⟨"666 (majority manuscripts; gematria of Neron Qesar)", false⟩
        , ⟨"616 (P115, Codex C; Latin spelling Nero Qesar)", false⟩ ] }
  ]

/-- Kernel-verified outcomes across the 32-passage cross-corpus benchmark
under `strictExtractionPolicy`:
- Exactly 3 of the 32 passages (`Mic 6:8`, `Matt 22:34-40`, `1 Tim 1:8-11`)
  directly extract a universal normative requirement with zero hidden bridges.
- All 5 manuscript-variant-sensitive passages (`Deut 32:8-9`, `Mark 16:1-8`,
  `John 7:53-8:11`, `1 Cor 14:33b-36`, `Rev 13:1-18`) strictly propagate
  `variantSensitive = true`.
- All 6 non-direct discourse frames (character speech `Gen 9`, dramatic foil
  `Job 4`, parable `Luke 14`, quoted slogans `1 Cor 6:12` & `1 Cor 7:1`,
  apocalyptic symbol `Rev 13`) are strictly flagged `blockedByDiscourseFrame = true`.
- Exactly 23 locally scoped passages strictly require an explicit `ScopeLift`
  bridge before any universalization. -/
theorem hardTextExtractionBenchmark_strict_audit :
    let verdicts := hardTextExtractionBenchmark.map (extractMeaning strictExtractionPolicy)
    verdicts.length = 32 ∧
    verdicts.countP (·.extractsUniversalNormDirectly) = 3 ∧
    verdicts.countP (·.variantSensitive) = 5 ∧
    verdicts.countP (·.blockedByDiscourseFrame) = 6 ∧
    verdicts.countP (fun v => !v.divineOrNarratorAttribution) = 6 ∧
    verdicts.countP (·.requiresExplicitScopeBridge) = 23 := by
  decide +kernel

/-! ## Corpus-Wide Automated Extractor Over ALL Deep Tier-1 Sources & Readings -/

private def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def listStartsWithEq : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => h == n && listStartsWithEq hs ns

private def listContainsEq : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, needle => listStartsWithEq (h :: hs) needle || listContainsEq hs needle

/-- Case-insensitive ASCII substring search for deterministic corpus scanning. -/
def containsAsciiCI (haystack needle : String) : Bool :=
  listContainsEq (haystack.toList.map asciiLowerChar) (needle.toList.map asciiLowerChar)

/-- True iff a string contains at least one non-ASCII original-language script
codepoint (Hebrew, Aramaic, Greek, Syriac, Arabic, Coptic, or accented polytonic
script). -/
def hasOriginalScriptChars (s : String) : Bool :=
  s.toList.any fun c => c.toNat ≥ 0x0370

/-- Anachronistic modern framework / commentary buzzwords that MUST NEVER be
smuggled into Layer 0-2 raw Scripture descriptions (they belong exclusively in
explicit Layer-4 formal bridge premises). -/
def forbiddenCommentaryTokens : List String :=
  [ "safeguarding"
  , "fiduciary"
  , "normative audit"
  , "structural capture"
  , "institutional capture"
  , "non-fungible"
  , "ontological"
  , "ontology"
  , "theodicy"
  , "hermeneutical"
  , "hermeneutic"
  , "apologetic"
  , "supersessionist"
  , "anti-judaism"
  , "patriarchal"
  , "democratization"
  , "epistemic"
  , "prosperity gospel"
  , "retribution theology"
  , "utilitarian"
  , "deontological"
  , "social falsifiability"
  , "worldview"
  ]

/-- Scan a text string for any anachronistic commentary or framework terms. -/
def detectCommentarySmuggling (text : String) : List String :=
  forbiddenCommentaryTokens.filter fun tok => containsAsciiCI text tok

/-- Deterministically infer observable Layer-2 `SpeechAct` family from a
Scripture anchor's literary genre field. Explicit prohibition and statutory
genres take priority ahead of prophetic oracle framing so statutory covenant
sanctions are not misclassified as descriptive reports. -/
def inferSpeechActFromGenre (genre : String) : SpeechAct :=
  let low := genre.toList.map asciiLowerChar
  let has (needle : String) : Bool := listContainsEq low needle.toList
  if has "lament" || has "imprecat" || has "complaint" then
    .lamentPetition
  else if has "proverb" || has "wisdom" || has "maxim" || has "dialogue" then
    .wisdomObservation
  else if has "hymn" || has "doxolog" || has "song" || has "psalm" || has "praise" then
    .doxologyHymn
  else if has "prohibit" then
    .prohibition
  else if has "law" || has "statute" || has "casuistic" || has "code" || has "command" || has "torah" || has "legal" || has "decalogue" || has "imperative" || has "sanction" || has "ordinance" then
    .conditionalStatute
  else if has "oracle" || has "prophe" || has "apocalyp" || has "vision" || has "woe" then
    .propheticOracle
  else if has "parable" || has "narrative" || has "biography" || has "history" || has "report" || has "account" || has "gospel" then
    .indicativeReport
  else
    .indicativeReport

/-- Deterministically infer observable Layer-2 `ScopeHorizon` from a Scripture
anchor's literal `addresseeScope` audience metadata. Preserves local-congregation
scoping for epistles addressed to named assemblies even when their subject matter
mentions universal humanity. Clause-level `statedClaimReach` (where a locally
addressed passage asserts a broader grammatical predicate) is modeled explicitly
and separately from `literalAddressee` in `DDF.Kernel.ForwardPremiseCompiler`. -/
def inferScopeFromAddressee (scopeStr : String) : ScopeHorizon :=
  let low := scopeStr.toList.map asciiLowerChar
  let has (needle : String) : Bool := listContainsEq low needle.toList
  let isNamedLocalAssembly :=
    has "corinth" || has "ephes" ||
    has "galat" || has "roman" ||
    has "philipp" || has "coloss" ||
    has "thessalon" || has "timothy" ||
    has "titus" || has "philemon" ||
    has "churches" || has "assembly" ||
    has "congregation" || has "believers"
  if !isNamedLocalAssembly &&
     (has "all humanity" || has "all nations" ||
      has "all peoples" || has "universal" ||
      has "all creation" || has "all flesh" ||
      has "creational" || has "human beings as such" ||
      has "humanity as such" || has "humankind" ||
      has "mortal") then
    .universalCreaturely
  else if has "eschatolog" || has "final judgment" ||
          has "new creation" then
    .eschatologicalHorizon
  else if isNamedLocalAssembly then
    .congregationLocal
  else if has "israel" || has "judah" ||
          has "sinai" || has "covenant" ||
          has "levit" || has "exile" ||
          has "jerusalem" || has "zion" then
    .covenantIsraelLocal
  else if has "episode" || has "david" ||
          has "saul" || has "moses" ||
          has "abraham" || has "noah" ||
          has "job" || has "disciples" ||
          has "pharisees" then
    .specificEpisode
  else
    .ambiguousScope

/-- Deterministically detect manuscript variant sensitivity from recorded
`TextualWitness` entries. -/
def inferVariantSensitivity (witnesses : List TextualWitness) : Bool :=
  witnesses.any fun w =>
    let combined := w.variantNote ++ " " ++ w.stability
    containsAsciiCI combined "major" ||
    containsAsciiCI combined "disputed" ||
    containsAsciiCI combined "omitted" ||
    containsAsciiCI combined "absent" ||
    containsAsciiCI combined "transpos" ||
    containsAsciiCI combined "interpolation" ||
    containsAsciiCI combined "longer ending" ||
    containsAsciiCI combined "lxx differs" ||
    containsAsciiCI combined "4qdeut" ||
    containsAsciiCI combined "616" ||
    containsAsciiCI combined "sense-altering"

/-- Per-source extracted profile produced live across the full Deep Tier-1 corpus. -/
structure CorpusExtractionEntry where
  sourceId : String
  kind : SourceKind
  hasPrimaryOriginalScript : Bool
  keyTermCount : Nat
  totalAttestedGlosses : Nat
  polysemousTermCount : Nat
  speechAct : Option SpeechAct
  scopeHorizon : Option ScopeHorizon
  variantSensitive : Bool
  requiresExplicitBridge : Bool
  commentaryLeakHits : List String
  deriving DecidableEq, Repr, Inhabited

/-- Run pure Layer 0-2 automated extraction on ANY `SourceRecord` in the corpus. -/
def extractSourceRecord (s : SourceRecord) : CorpusExtractionEntry :=
  match s.payload with
  | .scripture a =>
    let hasScript := hasOriginalScriptChars a.originalText
    let termCount := a.keyTerms.length
    let glossTotal := a.keyTerms.foldl (fun acc t => acc + t.glossRange.length) 0
    let polyCount := a.keyTerms.countP fun t => t.glossRange.length ≥ 2
    let act := inferSpeechActFromGenre a.genre
    let sc := inferScopeFromAddressee a.addresseeScope
    let varSens := inferVariantSensitivity a.witnesses
    let needsBridge := !isPrescriptiveSpeechAct act || isLocallyScoped sc || varSens
    let rawText := String.intercalate " "
      ([s.title, a.genre, a.addresseeScope] ++
       a.keyTerms.map (fun t => t.morphology ++ " " ++ String.intercalate " " t.glossRange) ++
       a.witnesses.map (fun w => w.variantNote))
    { sourceId := s.id
      kind := .scripture
      hasPrimaryOriginalScript := hasScript
      keyTermCount := termCount
      totalAttestedGlosses := glossTotal
      polysemousTermCount := polyCount
      speechAct := some act
      scopeHorizon := some sc
      variantSensitive := varSens
      requiresExplicitBridge := needsBridge
      commentaryLeakHits := detectCommentarySmuggling rawText }
  | .historical h =>
    { sourceId := s.id
      kind := .historical
      hasPrimaryOriginalScript := !h.originalExcerpt.isEmpty
      keyTermCount := 0
      totalAttestedGlosses := 0
      polysemousTermCount := 0
      speechAct := none
      scopeHorizon := some .specificEpisode
      variantSensitive := containsAsciiCI h.transmissionNotes "variant" || containsAsciiCI h.transmissionNotes "lacuna"
      requiresExplicitBridge := true
      commentaryLeakHits := [] }
  | .empirical e =>
    { sourceId := s.id
      kind := .empirical
      hasPrimaryOriginalScript := !e.quantitativeBounds.isEmpty
      keyTermCount := e.quantitativeBounds.length
      totalAttestedGlosses := e.quantitativeBounds.length
      polysemousTermCount := 0
      speechAct := none
      scopeHorizon := none
      variantSensitive := false
      requiresExplicitBridge := true
      commentaryLeakHits := [] }
  | .premise _ =>
    { sourceId := s.id
      kind := .formalPremise
      hasPrimaryOriginalScript := false
      keyTermCount := 0
      totalAttestedGlosses := 0
      polysemousTermCount := 0
      speechAct := none
      scopeHorizon := none
      variantSensitive := false
      requiresExplicitBridge := true
      commentaryLeakHits := [] }
  | .archiveScripture _ | .archiveLiterature _ =>
    { sourceId := s.id
      kind := s.kind
      hasPrimaryOriginalScript := false
      keyTermCount := 0
      totalAttestedGlosses := 0
      polysemousTermCount := 0
      speechAct := none
      scopeHorizon := none
      variantSensitive := false
      requiresExplicitBridge := true
      commentaryLeakHits := [] }

/-- Aggregate corpus-wide Meaning Extraction audit summary computed live over
all Deep Tier-1 primary sources, interpretive readings, and philology dossiers. -/
structure CorpusExtractionSummary where
  totalDeepSources : Nat
  scriptureCount : Nat
  scriptureWithOriginalScript : Nat
  totalKeyTerms : Nat
  totalAttestedGlosses : Nat
  totalPolysemousTerms : Nat
  scriptureVariantSensitive : Nat
  scriptureRequiringExplicitBridge : Nat
  scriptureDirectStrictCandidate : Nat
  scriptureCommentaryLeakSources : Nat
  scriptureCommentaryLeakIds : List (String × List String)
  readingCommentaryLeakCount : Nat
  readingCommentaryLeakIds : List (String × List String)
  historicalCount : Nat
  historicalWithOriginalExcerpt : Nat
  empiricalCount : Nat
  empiricalWithVerifiedBounds : Nat
  formalPremiseCount : Nat
  philologyDossierCount : Nat
  philologyRuledOutCount : Nat
  philologyConstrainedCount : Nat
  philologyAdmissibleCount : Nat
  benchmarkTotal : Nat
  benchmarkDirectUniversal : Nat
  benchmarkVariantSensitive : Nat
  benchmarkDiscourseBlocked : Nat
  benchmarkScopeBridgeRequired : Nat
  deriving Repr, Inhabited

/-- Execute the corpus-wide Meaning Extraction Engine across ALL Deep Tier-1
sources, readings, and philology dossiers. -/
def auditCorpusExtraction (deepSources : List SourceRecord)
    (readings : List ReadingOption)
    (dossiers : List PhilologicalDossier) : CorpusExtractionSummary :=
  let entries := deepSources.map extractSourceRecord
  let scEntries := entries.filter fun e => e.kind == .scripture
  let hisEntries := entries.filter fun e => e.kind == .historical
  let empEntries := entries.filter fun e => e.kind == .empirical
  let premEntries := entries.filter fun e => e.kind == .formalPremise
  let scLeaks := scEntries.filterMap fun e =>
    if e.commentaryLeakHits.isEmpty then none else some (e.sourceId, e.commentaryLeakHits)
  let scriptureSourceIds := scEntries.map CorpusExtractionEntry.sourceId
  let rdLeaks := readings.filterMap fun r =>
    if scriptureSourceIds.contains r.sourceId then
      let hits := detectCommentarySmuggling (r.label ++ " " ++ r.originalBasis)
      if hits.isEmpty then none else some (r.readingId, hits)
    else
      none
  let benchVerdicts := hardTextExtractionBenchmark.map (extractMeaning strictExtractionPolicy)
  { totalDeepSources := deepSources.length
    scriptureCount := scEntries.length
    scriptureWithOriginalScript := scEntries.countP (·.hasPrimaryOriginalScript)
    totalKeyTerms := scEntries.foldl (fun acc e => acc + e.keyTermCount) 0
    totalAttestedGlosses := scEntries.foldl (fun acc e => acc + e.totalAttestedGlosses) 0
    totalPolysemousTerms := scEntries.foldl (fun acc e => acc + e.polysemousTermCount) 0
    scriptureVariantSensitive := scEntries.countP (·.variantSensitive)
    scriptureRequiringExplicitBridge := scEntries.countP (·.requiresExplicitBridge)
    scriptureDirectStrictCandidate := scEntries.countP (fun e => !e.requiresExplicitBridge)
    scriptureCommentaryLeakSources := scLeaks.length
    scriptureCommentaryLeakIds := scLeaks
    readingCommentaryLeakCount := rdLeaks.length
    readingCommentaryLeakIds := rdLeaks
    historicalCount := hisEntries.length
    historicalWithOriginalExcerpt := hisEntries.countP (·.hasPrimaryOriginalScript)
    empiricalCount := empEntries.length
    empiricalWithVerifiedBounds := empEntries.countP (·.hasPrimaryOriginalScript)
    formalPremiseCount := premEntries.length
    philologyDossierCount := dossiers.length
    philologyRuledOutCount := countPhilologyStatus dossiers .linguisticallyRuledOut
    philologyConstrainedCount := countPhilologyStatus dossiers .linguisticallyConstrained
    philologyAdmissibleCount := countPhilologyStatus dossiers .linguisticallyAdmissible
    benchmarkTotal := benchVerdicts.length
    benchmarkDirectUniversal := benchVerdicts.countP (·.extractsUniversalNormDirectly)
    benchmarkVariantSensitive := benchVerdicts.countP (·.variantSensitive)
    benchmarkDiscourseBlocked := benchVerdicts.countP (·.blockedByDiscourseFrame)
    benchmarkScopeBridgeRequired := benchVerdicts.countP (·.requiresExplicitScopeBridge) }

end DDF.Kernel.MeaningExtraction
