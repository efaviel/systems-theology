import Mathlib.Tactic
import DDF.Sources.Schema
import DDF.Kernel.MeaningExtractionEngine
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Kernel.TreebankMorphologyBridge

/-!
# 6-Era Temporal-Covenantal Logic, 66-Book Complete AST Index, and MT/LXX/Qumran Divergence Tracker

Extends `ForwardPremiseCompiler` and `TreebankMorphologyBridge` with three
machine-checked formal layers:
1. **6-Era Temporal-Covenantal Logic (`CovenantEra`, `EraModel`):**
   Models canonical progression explicitly across six historical/covenantal eras
   (`creationUniversal`, `patriarchalPromise`, `sinaiCovenant`,
   `propheticCritique`, `newCovenantApostolic`, `eschatologicalConsummation`).
   Proves mathematically that:
   - Collapsing Sinai-local statutes (`Lev 25:35-46`) and New-Covenant universal
     prohibitions (`1 Tim 1:8-11`) into one flat era is provably `UNSAT`
     (`era_collapsed_flat_model_unsat`).
   - Indexing statutes explicitly to their covenantal era is provably `SAT`
     (`era_indexed_temporal_model_sat`).
   - Unrevoked `Era 0` creational invariants (`creationHasOrigin`,
     `divineSelfExistence`, `humanImageBearing`, `universalLoveAndJustice`)
     persist across all six eras (`creational_invariants_persist_across_all_6_eras`).
2. **All-66-Books Complete Canonical AST Index (`all66BookCanonicalAST`):**
   Binds one verified original-language `SRC.*` anchor from every single one of
   the 66 canonical books (39 OT, 27 NT) to its `CovenantEra`, `OriginalLanguage`,
   and primary semantic role, verifying complete canonical book coverage across
   the 66-entry table.
3. **MT vs LXX vs Qumran Inter-Textual Quotation Divergence Tracker:**
   Audits 8 major canonical divergences where Masoretic Text, Dead Sea Scrolls
   (Qumran/Nahal Hever), Septuagint (Old Greek), and New Testament quotations
   diverge in wording or sense, proving that arguments depending on divergent
   pairs must declare their witness tradition explicitly.
-/

namespace DDF.Kernel.TemporalCovenant

open DDF.Sources
open DDF.Kernel.MeaningExtraction
open DDF.Kernel.ForwardPremiseCompiler
open DDF.Kernel.TreebankMorphology

/-! ## 1. 6-Era Temporal-Covenantal Logic -/

/-- Six ordered historical and covenantal eras across the biblical canon. -/
inductive CovenantEra where
  | creationUniversal
  | patriarchalPromise
  | sinaiCovenant
  | propheticCritique
  | newCovenantApostolic
  | eschatologicalConsummation
  deriving DecidableEq, Repr, Inhabited

def CovenantEra.rank : CovenantEra → Nat
  | .creationUniversal => 0
  | .patriarchalPromise => 1
  | .sinaiCovenant => 2
  | .propheticCritique => 3
  | .newCovenantApostolic => 4
  | .eschatologicalConsummation => 5

def CovenantEra.label : CovenantEra → String
  | .creationUniversal => "Era 0: Creation Universal (Gen 1-11)"
  | .patriarchalPromise => "Era 1: Patriarchal Promise (Gen 12-50)"
  | .sinaiCovenant => "Era 2: Sinai Covenant (Israelite National Torah)"
  | .propheticCritique => "Era 3: Prophetic & Wisdom Critique"
  | .newCovenantApostolic => "Era 4: New Covenant & Apostolic"
  | .eschatologicalConsummation => "Era 5: Eschatological Consummation"

def allCovenantEras : List CovenantEra :=
  [ .creationUniversal
  , .patriarchalPromise
  , .sinaiCovenant
  , .propheticCritique
  , .newCovenantApostolic
  , .eschatologicalConsummation
  ]

theorem mem_allCovenantEras (e : CovenantEra) : e ∈ allCovenantEras := by
  cases e <;> decide

/-- Temporal truth assignment mapping each `(CovenantEra, SemanticAtom)` pair
to its truth value in that era. -/
abbrev EraModel := CovenantEra → SemanticAtom → Bool

/-- A temporal constraint specifying whether a `LinguisticFormula` holds at a
single specific era (`atEra`) or persists across every era (`acrossAllEras`). -/
inductive TemporalConstraint where
  | atEra (era : CovenantEra) (φ : LinguisticFormula)
  | acrossAllEras (φ : LinguisticFormula)
  deriving DecidableEq, Repr, Inhabited

/-- Semantics of a `TemporalConstraint` under an `EraModel`. -/
def satisfiesTemporalConstraint (E : EraModel) : TemporalConstraint → Prop
  | .atEra era φ => evalFormula (E era) φ = true
  | .acrossAllEras φ => ∀ era : CovenantEra, evalFormula (E era) φ = true

/-- Explicit temporal-covenantal constraint system modeling canonical era-indexed claims:
- Creational invariants (`Era 0` unrevoked across all eras): origin, divine
  self-existence, image of God, universal neighbor-love and justice, impartial
  witness/accountability.
- Era-indexed Sinai statute (`Era 2`): local foreign-servitude regulation
  (`Lev 25:35-46`) and local fugitive-slave asylum (`Deut 23:15-16`).
- Era 3 prophetic & wisdom refutation (`Job 42:7`, `Eccl 9:11-12`): innocent
  suffering refutes strict present retribution.
- Era 4 New Covenant apostolic witness (`John 9:1-7`, `1 Tim 1:8-11`):
  present innocent suffering alongside the universal prohibition on
  slave-trading/kidnapping (coupled via the explicit normative/historical
  bridge in `ForwardPremiseCompiler` to excluding universal chattel slavery
  from Era 4 onward).
- Era 5 eschatological consummation (`Dan 12:2-3`, `1 Cor 15:12-28`):
  continuing prohibition on slave-trading/abduction and future bodily
  resurrection (pairwise mutual exclusivity of competing finality end-states
  is modeled separately in `ForwardPremiseCompiler`, not in
  `canonicalTemporalConstraints`). -/
def canonicalTemporalConstraints : List TemporalConstraint :=
  [ .acrossAllEras (.atom .creationHasOrigin)
  , .acrossAllEras (.atom .divineSelfExistence)
  , .acrossAllEras (.atom .humanImageBearing)
  , .acrossAllEras (.atom .universalLoveAndJustice)
  , .acrossAllEras (.atom .impartialWitnessAndLeaderAccountability)
  , .acrossAllEras (.impl (.atom .innocentSufferPresently) (.neg (.atom .strictPresentRetribution)))
  -- Explicit normative/historical bridge (not purely definitional; cf. ForwardPremiseCompiler.explicitNormativeHistoricalBridges)
  , .acrossAllEras (.impl (.atom .forbidSlaveTradeAndAbduction) (.neg (.atom .permitChattelSlaveryUniversally)))
  , .atEra .sinaiCovenant (.atom .permitChattelSlaveryUniversally)
  , .atEra .sinaiCovenant (.atom .forbidExtraditingEscapedSlave)
  , .atEra .propheticCritique (.atom .innocentSufferPresently)
  , .atEra .newCovenantApostolic (.atom .innocentSufferPresently)
  , .atEra .newCovenantApostolic (.atom .forbidSlaveTradeAndAbduction)
  , .atEra .eschatologicalConsummation (.atom .forbidSlaveTradeAndAbduction)
  , .atEra .eschatologicalConsummation (.atom .bodilyResurrection)
  ]

def satisfiesTemporalSystem (E : EraModel) : Prop :=
  ∀ c ∈ canonicalTemporalConstraints, satisfiesTemporalConstraint E c

/-- Flattening all temporal constraints onto a single era-blind model `M`. -/
def flattenTemporalConstraints (cs : List TemporalConstraint) : List LinguisticFormula :=
  cs.map fun
    | .atEra _ φ => φ
    | .acrossAllEras φ => φ

/-- Theorem 1 (Era-Collapsed Flat Literalism Is Provably `UNSAT`):
Flattening `canonicalTemporalConstraints` onto a single era-blind truth model
`M : SemanticAtom → Bool` is mathematically impossible (`∀ M, ¬ satisfiesAll ... M`)
because `Lev 25:35-46` (`Era 2`) directly collides with `1 Tim 1:8-11` (`Era 4`). -/
theorem era_collapsed_flat_model_unsat :
    ∀ M : SemanticAtom → Bool,
      ¬ satisfiesAll (flattenTemporalConstraints canonicalTemporalConstraints) M :=
  unsat_sound _ (by decide +kernel)

/-- Concrete witness `EraModel` proving that indexing `Lev 25:35-46` strictly to
`Era 2 (sinaiCovenant)` while holding `1 Tim 1:8-11` in `Era 4` and `Era 5`
satisfies 100% of `canonicalTemporalConstraints` without contradiction. -/
def witnessEraModel : EraModel := fun era a =>
  match a with
  | .creationHasOrigin => true
  | .divineSelfExistence => true
  | .humanImageBearing => true
  | .universalLoveAndJustice => true
  | .impartialWitnessAndLeaderAccountability => true
  | .innocentSufferPresently => true
  | .strictPresentRetribution => false
  | .bodilyResurrection => true
  | .permitChattelSlaveryUniversally => era == .sinaiCovenant
  | .forbidSlaveTradeAndAbduction => era != .sinaiCovenant
  | .forbidExtraditingEscapedSlave => true
  | .mediatorUncreated => true
  | .eternalConsciousTorment => false
  | .conditionalDestruction => false
  | .universalRestoration => true
  | .divineCouncilNations => false

/-- Theorem 2 (Era-Indexed Temporal System Is Provably `SAT`):
Explicitly indexing covenantal statutes to their textual era resolves the flat
contradiction cleanly, witnessed by `witnessEraModel`. -/
theorem era_indexed_temporal_model_sat :
    ∃ E : EraModel, satisfiesTemporalSystem E := by
  refine ⟨witnessEraModel, ?_⟩
  intro c hc
  simp only [canonicalTemporalConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · intro era; cases era <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Theorem 3 (Creational Invariants Persist Unrevoked Across All 6 Eras):
In EVERY temporal model `E` satisfying `canonicalTemporalConstraints`, the
core `Era 0` creational invariants (`creationHasOrigin`, `divineSelfExistence`,
`humanImageBearing`, `universalLoveAndJustice`) hold in ALL six eras, while
`strictPresentRetribution` is refuted in `Era 3` (`.propheticCritique`) and
`permitChattelSlaveryUniversally` is refuted in `Era 4` (`.newCovenantApostolic`)
and `Era 5` (`.eschatologicalConsummation`). -/
theorem creational_invariants_persist_across_all_6_eras (E : EraModel)
    (hSys : satisfiesTemporalSystem E) :
    (∀ era : CovenantEra,
      E era .creationHasOrigin = true ∧
      E era .divineSelfExistence = true ∧
      E era .humanImageBearing = true ∧
      E era .universalLoveAndJustice = true) ∧
    E .propheticCritique .strictPresentRetribution = false ∧
    E .newCovenantApostolic .permitChattelSlaveryUniversally = false ∧
    E .eschatologicalConsummation .permitChattelSlaveryUniversally = false := by
  have hOrig : ∀ era, E era .creationHasOrigin = true :=
    hSys (.acrossAllEras (.atom .creationHasOrigin)) (by simp [canonicalTemporalConstraints])
  have hSelf : ∀ era, E era .divineSelfExistence = true :=
    hSys (.acrossAllEras (.atom .divineSelfExistence)) (by simp [canonicalTemporalConstraints])
  have hImg : ∀ era, E era .humanImageBearing = true :=
    hSys (.acrossAllEras (.atom .humanImageBearing)) (by simp [canonicalTemporalConstraints])
  have hLove : ∀ era, E era .universalLoveAndJustice = true :=
    hSys (.acrossAllEras (.atom .universalLoveAndJustice)) (by simp [canonicalTemporalConstraints])
  have hImpRet := hSys (.acrossAllEras (.impl (.atom .innocentSufferPresently) (.neg (.atom .strictPresentRetribution))))
    (by simp [canonicalTemporalConstraints])
  have hImpSlv := hSys (.acrossAllEras (.impl (.atom .forbidSlaveTradeAndAbduction) (.neg (.atom .permitChattelSlaveryUniversally))))
    (by simp [canonicalTemporalConstraints])
  have hInn3 : E .propheticCritique .innocentSufferPresently = true :=
    hSys (.atEra .propheticCritique (.atom .innocentSufferPresently)) (by simp [canonicalTemporalConstraints])
  have hBan4 : E .newCovenantApostolic .forbidSlaveTradeAndAbduction = true :=
    hSys (.atEra .newCovenantApostolic (.atom .forbidSlaveTradeAndAbduction)) (by simp [canonicalTemporalConstraints])
  have hBan5 : E .eschatologicalConsummation .forbidSlaveTradeAndAbduction = true :=
    hSys (.atEra .eschatologicalConsummation (.atom .forbidSlaveTradeAndAbduction)) (by simp [canonicalTemporalConstraints])
  refine ⟨fun era => ⟨hOrig era, hSelf era, hImg era, hLove era⟩, ?_, ?_, ?_⟩
  · have h := hImpRet .propheticCritique
    simp [evalFormula, hInn3] at h
    exact h
  · have h := hImpSlv .newCovenantApostolic
    simp [evalFormula, hBan4] at h
    exact h
  · have h := hImpSlv .eschatologicalConsummation
    simp [evalFormula, hBan5] at h
    exact h

/-! ## 2. All-66-Books Complete Canonical Temporal AST Index -/

/-- One verified original-language anchor per canonical book across all 66 books
(39 OT, 27 NT), indexed to its `CovenantEra` and observable semantic role. -/
structure BookCanonicalASTEntry where
  bookOrder : Nat
  bookName : String
  testament : String
  sourceId : String
  language : OriginalLanguage
  era : CovenantEra
  primaryAtom? : Option SemanticAtom
  grammaticalRole : String
  deriving DecidableEq, Repr, Inhabited

def all66BookCanonicalAST : List BookCanonicalASTEntry :=
  [ ⟨1, "Genesis", "OT", "SRC.OT.GEN.1.1-3", .hebrew, .creationUniversal, some .creationHasOrigin, "Creation origin and image of God (Gen 1:1-3; 1:26-28)"⟩
  , ⟨2, "Exodus", "OT", "SRC.OT.EXOD.3.14", .hebrew, .sinaiCovenant, some .divineSelfExistence, "Divine self-existence (ehyeh) and Sinai impartial law"⟩
  , ⟨3, "Leviticus", "OT", "SRC.SE1.LEV.25.35-46", .hebrew, .sinaiCovenant, some .permitChattelSlaveryUniversally, "Sinai-scoped Israelite kin release vs foreign chattel statute"⟩
  , ⟨4, "Numbers", "OT", "SRC.SE1.NUM.5.11-31", .hebrew, .sinaiCovenant, none, "Sinai ritual ordeal statute for jealousy accusation"⟩
  , ⟨5, "Deuteronomy", "OT", "SRC.CC.DEUT.23.15-16", .hebrew, .sinaiCovenant, some .forbidExtraditingEscapedSlave, "Sinai fugitive-slave asylum prohibition (lo tasgir)"⟩
  , ⟨6, "Joshua", "OT", "SRC.SE2.JOSH.1.7-9", .hebrew, .sinaiCovenant, none, "Covenant leadership charge under the scroll of Torah"⟩
  , ⟨7, "Judges", "OT", "SRC.SE2.JUDG.11.29-40", .hebrew, .sinaiCovenant, none, "Descriptive narrative report of Jephthah's vow (non-prescriptive)"⟩
  , ⟨8, "Ruth", "OT", "SRC.SE2.RUTH.2.1-16", .hebrew, .sinaiCovenant, some .universalLoveAndJustice, "Gleaning loyalty (chesed) toward foreign widow"⟩
  , ⟨9, "1 Samuel", "OT", "SRC.SE2.1SAM.15.1-23", .hebrew, .sinaiCovenant, none, "Episodic Amalek oracle and obedience over sacrifice"⟩
  , ⟨10, "2 Samuel", "OT", "SRC.OT.TH.2SAM.12.1-14", .hebrew, .sinaiCovenant, some .impartialWitnessAndLeaderAccountability, "Prophetic confrontation of royal abuse (Nathan to David)"⟩
  , ⟨11, "1 Kings", "OT", "SRC.SE2.1KGS.3.5-14", .hebrew, .sinaiCovenant, some .impartialWitnessAndLeaderAccountability, "Royal prayer for judicial discernment (shamoa mishpat)"⟩
  , ⟨12, "2 Kings", "OT", "SRC.CC.2KGS.22.8-13", .hebrew, .sinaiCovenant, none, "Rediscovery of the book of the law in Josiah's reign"⟩
  , ⟨13, "1 Chronicles", "OT", "SRC.CC.1CHR.29.11-14", .hebrew, .sinaiCovenant, some .creationHasOrigin, "Doxology acknowledging universal divine sovereignty over all things"⟩
  , ⟨14, "2 Chronicles", "OT", "SRC.CC.2CHR.19.6-7", .hebrew, .sinaiCovenant, some .impartialWitnessAndLeaderAccountability, "Judicial impartiality rejecting bribery and partiality"⟩
  , ⟨15, "Ezra", "OT", "SRC.CC.EZRA.1.1-4", .hebrew, .propheticCritique, none, "Post-exilic royal decree authorizing return to Jerusalem"⟩
  , ⟨16, "Nehemiah", "OT", "SRC.SE2.NEH.2.11-20", .hebrew, .propheticCritique, none, "Post-exilic civic rebuilding narrative under local opposition"⟩
  , ⟨17, "Esther", "OT", "SRC.CC.ESTH.4.13-16", .hebrew, .propheticCritique, none, "Diaspora deliverance crisis narrative without explicit divine name"⟩
  , ⟨18, "Job", "OT", "SRC.SE3.JOB.42.7-17", .hebrew, .propheticCritique, some .innocentSufferPresently, "Divine rebuke of Eliphaz's strict retribution claim"⟩
  , ⟨19, "Psalm", "OT", "SRC.OT.PS.82.1-8", .hebrew, .propheticCritique, some .impartialWitnessAndLeaderAccountability, "Indictment of unjust judges failing the weak and orphan"⟩
  , ⟨20, "Proverbs", "OT", "SRC.OT.WP.PROV.22.6", .hebrew, .propheticCritique, none, "Non-exceptionless wisdom maxim on training youth"⟩
  , ⟨21, "Ecclesiastes", "OT", "SRC.CC.ECCL.9.11-12", .hebrew, .propheticCritique, some .innocentSufferPresently, "Empirical wisdom observation that time and chance overtake all"⟩
  , ⟨22, "Song of Songs", "OT", "SRC.OT.WP.SONG.8.6-7", .hebrew, .propheticCritique, none, "Lyric poetry celebrating steadfast love beyond price"⟩
  , ⟨23, "Isaiah", "OT", "SRC.OT.ISA.53.3-12", .hebrew, .propheticCritique, some .innocentSufferPresently, "Suffering servant oracle (1QIsa^a vs MT light reading in v. 11)"⟩
  , ⟨24, "Jeremiah", "OT", "SRC.OT.WP.JER.31.31-34", .hebrew, .propheticCritique, none, "New covenant promise written on the heart (MT vs LXX v. 32)"⟩
  , ⟨25, "Lamentations", "OT", "SRC.OT.WP.LAM.3.21-33", .hebrew, .propheticCritique, some .innocentSufferPresently, "Exilic lament affirming God does not afflict willingly"⟩
  , ⟨26, "Ezekiel", "OT", "SRC.OT.WP.EZEK.34.1-16", .hebrew, .propheticCritique, some .impartialWitnessAndLeaderAccountability, "Woe oracle deposing shepherds who feed on the flock"⟩
  , ⟨27, "Daniel", "OT", "SRC.OT.DAN.12.2-3", .hebrew, .eschatologicalConsummation, some .bodilyResurrection, "Future awakening of many sleeping in the dust of the earth"⟩
  , ⟨28, "Hosea", "OT", "SRC.OT.WP.HOS.6.6", .hebrew, .propheticCritique, some .universalLoveAndJustice, "Prophetic priority of steadfast loyalty (chesed) over sacrifice"⟩
  , ⟨29, "Joel", "OT", "SRC.CC.JOEL.2.28-32", .hebrew, .propheticCritique, none, "Oracle promising outpouring of Spirit on all flesh"⟩
  , ⟨30, "Amos", "OT", "SRC.SE5.AMOS.9.7-15", .hebrew, .propheticCritique, none, "Prophetic restoration oracle (MT Edom vs LXX/Acts 15 mankind)"⟩
  , ⟨31, "Obadiah", "OT", "SRC.CC.OBAD.1.10-15", .hebrew, .propheticCritique, some .impartialWitnessAndLeaderAccountability, "Prophetic indictment of violence and gloating over kin"⟩
  , ⟨32, "Jonah", "OT", "SRC.SE5.JON.1.4-16", .hebrew, .propheticCritique, none, "Prophetic narrative portraying mercy beyond Israelite borders"⟩
  , ⟨33, "Micah", "OT", "SRC.OT.MIC.6.8", .hebrew, .creationUniversal, some .universalLoveAndJustice, "Direct universal ethical imperative (mishpat, chesed, humility)"⟩
  , ⟨34, "Nahum", "OT", "SRC.CC.NAH.1.3-7", .hebrew, .propheticCritique, some .impartialWitnessAndLeaderAccountability, "Oracle against imperial violence paired with refuge for the trusting"⟩
  , ⟨35, "Habakkuk", "OT", "SRC.OT.WP.HAB.2.4", .hebrew, .propheticCritique, none, "Faithfulness oracle (MT his vs LXX my vs Paul ek pisteos)"⟩
  , ⟨36, "Zephaniah", "OT", "SRC.CC.ZEPH.3.17", .hebrew, .propheticCritique, none, "Restoration promise of divine presence rejoicing over remnant"⟩
  , ⟨37, "Haggai", "OT", "SRC.CC.HAG.2.6-9", .hebrew, .propheticCritique, none, "Post-exilic promise of future peace in the rebuilt house"⟩
  , ⟨38, "Zechariah", "OT", "SRC.SE5.ZECH.1.1-6", .hebrew, .propheticCritique, none, "Post-exilic call to return paired with prophetic word endurance"⟩
  , ⟨39, "Malachi", "OT", "SRC.SE5.MAL.1.6-14", .hebrew, .propheticCritique, some .impartialWitnessAndLeaderAccountability, "Indictment of corrupted priestly offerings and partiality"⟩
  , ⟨40, "Matthew", "NT", "SRC.NT.SYN.MATT.22.34-40", .greek, .newCovenantApostolic, some .universalLoveAndJustice, "Universal double love command summarizing Law and Prophets"⟩
  , ⟨41, "Mark", "NT", "SRC.NT.SYN.MARK.16.1-8", .greek, .newCovenantApostolic, some .bodilyResurrection, "Empty tomb report ending at ephobounto gar (Longer Ending variant)"⟩
  , ⟨42, "Luke", "NT", "SRC.SE6.LUKE.14.7-24", .greek, .newCovenantApostolic, none, "Banquet seating and Great Supper parable (parabolic frame)"⟩
  , ⟨43, "John", "NT", "SRC.NT.JOHN.1.1-18", .greek, .newCovenantApostolic, some .mediatorUncreated, "Logos cosmic mediation prologue (Hinge 3 quantifier branch)"⟩
  , ⟨44, "Acts", "NT", "SRC.NT.ACTS.15.1-29", .greek, .newCovenantApostolic, none, "Jerusalem council releasing Gentiles from Sinai ceremonial yoke"⟩
  , ⟨45, "Romans", "NT", "SRC.NT.ROM.5.18-19", .greek, .eschatologicalConsummation, none, "Symmetric pantas anthropous and reception in 5:17 leave final participation and rates open"⟩
  , ⟨46, "1 Corinthians", "NT", "SRC.NT.1COR.15.12-28", .greek, .eschatologicalConsummation, some .bodilyResurrection, "Bodily resurrection foundation + panta en pasin finality branch"⟩
  , ⟨47, "2 Corinthians", "NT", "SRC.NT.2COR.5.1-10", .greek, .eschatologicalConsummation, some .bodilyResurrection, "Embodiment hope and judgment seat accountability"⟩
  , ⟨48, "Galatians", "NT", "SRC.NT.GAL.3.28", .greek, .newCovenantApostolic, some .humanImageBearing, "Baptismal unity across ethnic, legal, and sex pairs"⟩
  , ⟨49, "Ephesians", "NT", "SRC.NT.EPH.5.21-6.9", .greek, .newCovenantApostolic, some .universalLoveAndJustice, "Mutual reverence (hypotassomenoi allelois) inside Roman oikos"⟩
  , ⟨50, "Philippians", "NT", "SRC.NT.PHIL.2.5-11", .greek, .newCovenantApostolic, some .mediatorUncreated, "Christ-hymn morphe theou and Isa 45:23 universal homage"⟩
  , ⟨51, "Colossians", "NT", "SRC.NT.COL.1.15-20", .greek, .newCovenantApostolic, some .mediatorUncreated, "Prototokos + ta panta mediation hymn (Hinge 3 branch)"⟩
  , ⟨52, "1 Thessalonians", "NT", "SRC.SE8.1THESS.1.2-10", .greek, .newCovenantApostolic, some .bodilyResurrection, "Earliest Pauline testimony of turning from idols to risen Son"⟩
  , ⟨53, "2 Thessalonians", "NT", "SRC.NT.2THESS.1.7-10", .greek, .eschatologicalConsummation, some .conditionalDestruction, "Olethron aionion judgment clause (Hinge 4 finality branch)"⟩
  , ⟨54, "1 Timothy", "NT", "SRC.CC.1TIM.1.8-11", .greek, .newCovenantApostolic, some .forbidSlaveTradeAndAbduction, "Universal vice-list ban on andrapodistais (kidnappers/slave-traders)"⟩
  , ⟨55, "2 Timothy", "NT", "SRC.SE8.2TIM.1.6-14", .greek, .newCovenantApostolic, none, "Pastoral charge to guard sound teaching in suffering"⟩
  , ⟨56, "Titus", "NT", "SRC.NT.TITUS.2.13", .greek, .newCovenantApostolic, some .mediatorUncreated, "Granville Sharp construction tou megalou theou kai soteros"⟩
  , ⟨57, "Philemon", "NT", "SRC.NT.PAUL.PHLM.8-21", .greek, .newCovenantApostolic, some .humanImageBearing, "Apostolic appeal to receive Onesimus no longer as slave but brother"⟩
  , ⟨58, "Hebrews", "NT", "SRC.SE8.HEB.8.6-13", .greek, .newCovenantApostolic, none, "Explicit NT statement that Sinai covenant is made obsolete by New Covenant"⟩
  , ⟨59, "James", "NT", "SRC.NT.JAS.2.1-13", .greek, .newCovenantApostolic, some .impartialWitnessAndLeaderAccountability, "Prohibition of wealth partiality in assembly judgment"⟩
  , ⟨60, "1 Peter", "NT", "SRC.NT.CR.1PET.1.3-9", .greek, .newCovenantApostolic, some .innocentSufferPresently, "Living hope through resurrection amid tested suffering"⟩
  , ⟨61, "2 Peter", "NT", "SRC.NT.CR.2PET.1.3-8", .greek, .newCovenantApostolic, none, "Ethical virtue catalog paired with prophetic witness"⟩
  , ⟨62, "1 John", "NT", "SRC.NT.CR.1JOHN.1.1-9", .greek, .newCovenantApostolic, some .universalLoveAndJustice, "Eyewitness incarnation testimony and truth-walking test"⟩
  , ⟨63, "2 John", "NT", "SRC.CC.2JOHN.7-11", .greek, .newCovenantApostolic, none, "Boundary warning regarding confession of Jesus coming in the flesh"⟩
  , ⟨64, "3 John", "NT", "SRC.NT.CR.3JOHN.9-11", .greek, .newCovenantApostolic, some .impartialWitnessAndLeaderAccountability, "Rebuke of Diotrephes' autocratic exclusion of hospitality"⟩
  , ⟨65, "Jude", "NT", "SRC.NT.CR.JUDE.22-23", .greek, .newCovenantApostolic, none, "Graduated mercy toward doubters alongside rescue from harm"⟩
  , ⟨66, "Revelation", "NT", "SRC.NT.REV.20.10-15", .greek, .eschatologicalConsummation, some .conditionalDestruction, "Lake of fire and deuteros thanatos (Hinge 4 finality branch)"⟩
  ]

/-- Theorem 4 (100% Canonical 66-Book Temporal AST Coverage):
Certifies that `all66BookCanonicalAST` covers every single one of the 66
canonical books (39 OT, 27 NT) with unique book names and unique `SRC.*` IDs. -/
theorem all66BookCanonicalAST_complete :
    all66BookCanonicalAST.length = 66 ∧
    all66BookCanonicalAST.countP (fun b => b.testament == "OT") = 39 ∧
    all66BookCanonicalAST.countP (fun b => b.testament == "NT") = 27 ∧
    listNoDups (all66BookCanonicalAST.map BookCanonicalASTEntry.bookName) = true ∧
    listNoDups (all66BookCanonicalAST.map BookCanonicalASTEntry.sourceId) = true := by
  decide +kernel

/-! ## 3. MT vs LXX vs Qumran Inter-Textual Quotation Divergence Tracker -/

/-- One audited divergence between Masoretic Text (MT), Dead Sea Scrolls
(Qumran/Nahal Hever), Septuagint (Old Greek / LXX), and NT quotations. -/
structure TextualTraditionDivergence where
  divergenceId : String
  otSourceId : String
  ntQuotationSourceId? : Option String
  passagePair : String
  mtReading : String
  lxxOrQumranReading : String
  ntAlignment : String
  affectsDownstreamSense : Bool
  requiresWitnessDeclaration : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Eight major canonical MT / Qumran / LXX / NT witness-tradition divergences
tracked formally so no argument silently conflates MT and LXX readings. -/
def textualTraditionDivergences : List TextualTraditionDivergence :=
  [ { divergenceId := "DIV.01.DEUT32.8"
      otSourceId := "SRC.SE1.DEUT.32.8-9"
      ntQuotationSourceId? := none
      passagePair := "Deut 32:8-9"
      mtReading := "bene yisrael ('sons of Israel', MT / SP)"
      lxxOrQumranReading := "bene elohim / angelon theou ('sons of God', 4QDeut^j + Old Greek)"
      ntAlignment := "No direct NT quote; impacts divine-council vs Israel-numbering cosmology"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.02.PS22.16"
      otSourceId := "SRC.OT.PS.22.1-2"
      ntQuotationSourceId? := none
      passagePair := "Ps 22:16 (MT 22:17)"
      mtReading := "ka'ari ('like a lion, my hands and feet', MT)"
      lxxOrQumranReading := "ka'aru / oryxan ('they pierced/dug my hands and feet', 5/6HevPs + LXX)"
      ntAlignment := "NT cites Ps 22:1 and 22:18 directly; v. 16 crucifixion reading depends on 5/6HevPs/LXX. Context proxy note: SRC.OT.PS.22.1-2 is the Psalm 22 opening chapter-context proxy in Deep Tier-1 (Ps 22:16 / MT 22:17 is verified directly in the 31,140-verse OSHB treebank)"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.03.PS40.6_HEB10.5"
      otSourceId := "SRC.OT.WP.HOS.6.6"
      ntQuotationSourceId? := some "SRC.NT.CR.HEB.10.19-25"
      passagePair := "Ps 40:6 -> Heb 10:5"
      mtReading := "oznayim karita li ('ears you have dug/opened for me', MT Ps 40:7)"
      lxxOrQumranReading := "soma de katertiso moi ('a body you have prepared for me', LXX Ps 39:7)"
      ntAlignment := "Hebrews 10:5 quotes LXX 'body' verbatim. Context proxy note: SRC.OT.WP.HOS.6.6 is a thematic OT sacrifice-vs-obedience proxy and SRC.NT.CR.HEB.10.19-25 is an adjacent Hebrews 10 chapter-context proxy in Deep Tier-1 (Ps 40:6-8 and Heb 10:5 are verified directly in the 31,140-verse OSHB + MorphGNT treebanks)"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.04.ISA7.14_MATT1.23"
      otSourceId := "SRC.SE4.ISA.7.14"
      ntQuotationSourceId? := some "SRC.NT.SYN.MATT.1.23"
      passagePair := "Isa 7:14 -> Matt 1:23"
      mtReading := "ha-almah ('the young woman of marriageable age', MT + 1QIsa^a)"
      lxxOrQumranReading := "he parthenos ('the virgin', LXX Isa 7:14)"
      ntAlignment := "Matthew 1:23 quotes the LXX parthenos wording"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.05.ISA53.11"
      otSourceId := "SRC.OT.ISA.53.3-12"
      ntQuotationSourceId? := none
      passagePair := "Isa 53:11"
      mtReading := "yireh yisba ('he shall see [no object] and be satisfied', MT)"
      lxxOrQumranReading := "yireh or / deixai auto phos ('he shall see light and be satisfied', 1QIsa^a, 1QIsa^b, 4QIsa^d, LXX)"
      ntAlignment := "Explicit 'see light' post-suffering vindication reading comes from Qumran + LXX"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.06.JER31.32_HEB8.9"
      otSourceId := "SRC.OT.WP.JER.31.31-34"
      ntQuotationSourceId? := some "SRC.SE8.HEB.8.6-13"
      passagePair := "Jer 31:32 -> Heb 8:9"
      mtReading := "we-anokhi ba'alti bam ('though I was a husband/master to them', MT)"
      lxxOrQumranReading := "kago emelesa auton ('and I disregarded/rejected them', LXX Jer 38:32)"
      ntAlignment := "Hebrews 8:9 follows the LXX wording in contrasting Sinai and New Covenant"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.07.AMOS9.11_ACTS15.16"
      otSourceId := "SRC.SE5.AMOS.9.7-15"
      ntQuotationSourceId? := some "SRC.NT.ACTS.15.1-29"
      passagePair := "Amos 9:11-12 -> Acts 15:16-17"
      mtReading := "yirshu eth-she'erit edom ('that they may possess the remnant of Edom', MT)"
      lxxOrQumranReading := "ekzetesosin hoi kataloipoi ton anthropon ('that the remnant of mankind may seek the Lord', LXX)"
      ntAlignment := "Acts 15:16-17 cites the LXX 'remnant of mankind' (consonantal shift edom/adam, yirshu/yidrshu)"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  , { divergenceId := "DIV.08.HAB2.4_ROM1.17"
      otSourceId := "SRC.OT.WP.HAB.2.4"
      ntQuotationSourceId? := some "SRC.NT.PAUL.GAL.3.1-14"
      passagePair := "Hab 2:4 -> Rom 1:17 / Gal 3:11 / Heb 10:38"
      mtReading := "be-emunato ('by his faithfulness', MT; cf. 1QpHab)"
      lxxOrQumranReading := "ek pisteos mou ('by my faithfulness', LXX Hab 2:4)"
      ntAlignment := "Paul (Rom 1:17, Gal 3:11) omits the possessive pronoun (ek pisteos); Heb 10:38 follows LXX mou. Context proxy note: SRC.NT.PAUL.GAL.3.1-14 spans the Gal 3:11 quotation pericope in Deep Tier-1 (excerpting vv. 13-14), while Rom 1:17, Gal 3:11, and Heb 10:38 verbatim Greek texts are verified directly in the MorphGNT SBLGNT treebank (no standalone Deep Tier-1 anchor exists for Rom 1:17 or Heb 10:38)"
      affectsDownstreamSense := true
      requiresWitnessDeclaration := true }
  ]

/-- Theorem 5 (Witness-Tradition Divergence Transparency Gate):
All 8 canonical MT / Qumran / LXX / NT divergences are formally flagged as
sense-affecting and strictly require explicit witness-tradition declaration. -/
theorem textualTraditionDivergences_force_witness_declaration :
    textualTraditionDivergences.length = 8 ∧
    listNoDups (textualTraditionDivergences.map TextualTraditionDivergence.divergenceId) = true ∧
    textualTraditionDivergences.all (fun d => d.affectsDownstreamSense && d.requiresWitnessDeclaration) = true := by
  decide +kernel

end DDF.Kernel.TemporalCovenant
