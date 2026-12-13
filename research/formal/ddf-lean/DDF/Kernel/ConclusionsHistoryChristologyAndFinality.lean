import DDF.Kernel.ConclusionSchema
import DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds
import DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
import DDF.History.ArchaeologyChronologyAndStratigraphy
import DDF.History.CanonFormationAndTextualTransmission
import DDF.History.GenealogyDemographyAndHumanOrigins
import DDF.History.HistoricalInferenceAndBayesianTestimony
import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Theology.AtonementModelsComparativeTaxonomy
import DDF.Theology.GraceFreedomAndNonCoercivePersuasion
import DDF.Theology.IncarnationTwoNaturesLogicalConsistency
import DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment
import DDF.Theology.NewCreationResurrectionAndContinuity
import DDF.Theology.PrayerPetitionAndProvidentialInteraction
import DDF.UnifiedReality.CrossLayerSpine.HistoryTestimonyAndWorldviewSelection
import DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality

namespace DDF.Kernel

/-- Historical, theological and finality results with their premises and textual readings. -/
def historyChristologyFinalityConclusions : List ConclusionEntry :=
  -- History and canon
  [ { id := "K.HIS.001"
      domain := .historyAndCanon
      title := "When a finite stratigraphy can be dated"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.History.ArchaeologyChronologyAndStratigraphy.finite_chronology_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HIS.TELDAN"
            readingIds := ["R.HIS.TELDAN.DYNASTIC_CORROBORATION"]
            role :=
              "Secondary deposition distinguishes the date of the inscription from its archaeological \
               context. Fragment A was reused in a wall, B1 lay in debris above the pavement, and B2 \
               was reused in paving at the base of a wall."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.CAIAPHAS.OSSUARY"
            readingIds := []
            role := "Provides a first-century CE archaeological find from an undisturbed pre-70 CE Jerusalem tomb, illustrating a primary stratigraphic terminus ante quem in contrast to Tel Dan's secondary reuse."
            kind := .textualWitness } ]
      formalStatement :=
        "A finite Harris matrix has a chronology within all its date windows exactly when each \
         lower bound is at most its upper bound and, along every nonempty precedence path, the \
         first lower bound is strictly below the last upper bound."
      boundaryNote :=
        "Dates are real numbers in closed windows. The strict inequality must hold across the \
         entire path, including paths through several deposits."
      flipsUnderReadings := [] }
  , { id := "K.HIS.002"
      domain := .historyAndCanon
      title := "How much an unsuccessful search changes the odds"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.History.ArchaeologyChronologyAndStratigraphy.posterior_odds_after_miss
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES", "R.PREM.EPIST.IMPRECISE_CREDAL"]
            role :=
              "The formula uses one probability measure. A family of measures can supply different \
               coverage and sensitivity values."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.PILATE.STONE"
            readingIds := ["R.HIS.PILATE_STONE.PREFECT_TITLE"]
            role :=
              "The block recovered in secondary use illustrates what counts as a find. It supplies \
               neither survey coverage nor detection sensitivity."
            kind := .textualWitness } ]
      formalStatement :=
        "After a miss, the odds of presence equal the prior odds of presence times (1 - f*d), where \
         f is coverage given presence and d is detection given presence and coverage."
      boundaryNote :=
        "Presence, coverage and recovery are measurable. Presence and absence both have positive \
         prior mass, and every find lies in both the covered region and the presence event."
      flipsUnderReadings := [] }
  , { id := "K.HIS.003"
      domain := .historyAndCanon
      title := "Two crossing error patterns exclude a single-parent tree"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.History.CanonFormationAndTextualTransmission.MixedCopy.mixed_table_excludes_stemma
      dependsOn := ["K.MAT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.HIS.DSS.1QISAA"
            readingIds := ["R.HIS.1QISAA.MACRO_STABILITY", "R.HIS.1QISAA.PLURIFORM_TEXT_STREAMS"]
            role :=
              "The scroll's textual agreements and variants motivate the descent question. Its \
               conventional palaeographic date is in the second century BCE. The Arizona two-sigma \
               radiocarbon ranges are 356 to 291 and 250 to 103 BCE. The three-tip example uses only \
               the error patterns."
            kind := .textualWitness } ]
      formalStatement :=
        "No rooted single-parent stemma with two conjunctive errors and three sampled tips \
         reproduces the mixed table whose error supports are {0, 1} and {1, 2}."
      boundaryNote :=
        "Each error has one origin, is inherited along every edge, and traces back through a \
         carrier parent. The two supports intersect at tip 1 and neither contains the other."
      flipsUnderReadings := [] }
  , { id := "K.HIS.004"
      domain := .historyAndCanon
      title := "A transfer can be invisible at every sampled tip"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.History.CanonFormationAndTextualTransmission.MixedCopy.undetected_transfer
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HIS.P66.P75"
            readingIds :=
              [ "R.HIS.P66P75.EARLY_ARCHETYPE_FIDELITY"
              , "R.HIS.P66P75.COPY_DEPENDENCE_BOUND" ]
            role :=
              "P75 and Vaticanus agree closely in much of their shared text. A fourth-century date has \
               been argued for P75. Dating their textual tradition requires independent manuscript \
               dating. The countermodel tests one collated mark."
            kind := .textualWitness } ]
      formalStatement :=
        "Collating the left innovation alone gives the same readings at all three copies in two \
         networks. The edge from the right exemplar to copy 1 occurs in only one network."
      boundaryNote :=
        "The equality concerns a single collated mark. Adding the right innovation exposes crossing \
         supports in the mixed network."
      flipsUnderReadings := [] }
  , { id := "K.HIS.005"
      domain := .historyAndCanon
      title := "Codex contents and use can agree while recognition differs"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.History.CanonFormationAndTextualTransmission.CodexRecord.inclusion_and_use_countermodels
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HIS.MURATORIAN"
            readingIds := []
            role :=
              "The list distinguishes public liturgical recognition from private edifying reading."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.JUSTIN.1APOL"
            readingIds := []
            role := "Documents mid-second-century Sunday liturgical reading of written Gospels ('memoirs of the apostles') alongside the prophets."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.IRENAEUS.ADVHAER"
            readingIds := []
            role := "Attests explicit fourfold Gospel canon recognition across Gaul, Rome, and Asia Minor by c. 180 CE, distinguishing recognized canon from wider circulation."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.GOSPEL.THOMAS"
            readingIds := ["R.HISX.GOSPEL.THOMAS.INTERPRETATION_AND_LIFE"]
            role := "Supplies a circulated sayings collection whose preservation and private reading differed from public liturgical recognition as canonical."
            kind := .textualWitness } ]
      formalStatement :=
        "Two codices have identical contents and use records. Work 0 is present and unused. Work 1 \
         is read in liturgy and devotion, yet nobody lists it in the first codex and only the \
         scribe lists it in the second. All attestors list work 2 in the first codex."
      boundaryNote :=
        "Recognition is recorded per attestor. In these specimens there is no map of recognition \
         records over the identity on syntax from the first to the second."
      flipsUnderReadings := [] }
  , { id := "K.HIS.006"
      domain := .historyAndCanon
      title := "A universal ancestor can leave no detectable block in a finite panel"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.History.GenealogyDemographyAndHumanOrigins.universalAncestor_panel_limit
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
            readingIds := ["R.EMPX.GENOMICS.STRUCTURED_POPULATION_ANCESTRY"]
            role :=
              "The genomic record motivates distinguishing marker ancestry from descent through a \
               pedigree. The geometric probability bound is a model premise."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.HOMO.SAPIENS.HUBLIN"
            readingIds := []
            role := "Supplies the Jebel Irhoud fossil horizon (315 kyr, [280, 350] kyr) calibrating deep-time Homo sapiens pedigree depth against genomic marker dilution."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Fix a finite marker panel and one sampled descendant at each generation. Suppose the ancestor \
         is universal in every realization at every generation, each locus-carriage event is \
         measurable, and its probability at generation index g is at most r^g for a common 0 < r < 1. \
         Then the probability of universal ancestry together with an empty inherited panel tends to \
         one."
      boundaryNote :=
        "The probability bound applies to each marker. The union bound over the finite panel suffices \
         even when marker-carriage events are dependent."
      flipsUnderReadings := [] }
  , { id := "K.HIS.007"
      domain := .historyAndCanon
      title := "A universal parent and a much older paternal common ancestor"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.History.GenealogyDemographyAndHumanOrigins.MarkerDating.universal_parent_with_older_y_mrca
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
            readingIds := ["R.EMPX.GENOMICS.STRUCTURED_POPULATION_ANCESTRY"]
            role :=
              "The comparison concerns pedigree and marker dates. The two-line construction \
               supplies its own founders and sample."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every natural k, the two-line pedigree at generation k + 1 has a universal mother one \
         generation back. Its two sampled sons have a most recent common paternal ancestor k + 1 \
         generations back, at the depth of an exclusive founding pair."
      boundaryNote :=
        "Universality requires one ancestral path to each descendant. An exclusive pair at depth d \
         must contain every path endpoint there. With sex-respecting parents, such a pair at \
         positive depth bounds both sampled paternal and maternal common-ancestor ages by d."
      flipsUnderReadings := [] }
  , { id := "K.HIS.008"
      domain := .historyAndCanon
      title := "An additional unanimous report can lower the likelihood ratio"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony.exists_unanimity_decrease
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.LATENT_COPY_MIX", "R.PREM.EPIST.INDEPENDENT_WITNESSES"]
            role :=
              "The copying weight determines whether repeated unanimity eventually loses weight or \
               follows the independent product law."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.LUKE.1.1-4"
            readingIds :=
              [ "R.GA.LUKE1.EYEWITNESS_INQUIRY"
              , "R.GA.LUKE1.LITERARY_CREDENTIALS"
              , "R.PHIL.PLW011.R1"
              , "R.PHIL.PLW011.R2" ]
            role :=
              "The prologue motivates distinguishing fresh interviews from dependence on prior \
               accounts."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.JOSEPHUS.ANT.18.63"
            readingIds := ["R.HIS.JOSEPHUS18.PARTIAL_CORE",
           "R.HIS.JOSEPHUS18.FULL_INTERPOLATION"]
            role := "Illustrates how suspected scribal interpolation or Christian copy dependence directly alters whether a surviving text adds independent corroborative weight."
            kind := .textualWitness } ]
      formalStatement :=
        "With latent copy probability 0 < c < 1 and affirmation probabilities 0 < f < t < 1, there \
         is an N at least two such that every increase from n to n + 1 unanimous reports strictly \
         lowers the factor for n at least N."
      boundaryNote :=
        "The copied component repeats one draw and the independent component takes n draws. At c = \
         0 the factor is (t/f)^n. For the positive mixture in the theorem it converges to t/f."
      flipsUnderReadings := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PHIL.PLW011.R1", "R.PHIL.PLW011.R2"] }
  , { id := "K.HIS.009"
      domain := .historyAndCanon
      title := "Prior cutoff for a costly published report"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.History.HistoricalInferenceAndBayesianTestimony.costly_report_prior_cutoff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role :=
              "Supplies the point-probability interpretation of the two publication rates."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.LUCIAN.PEREGR.11"
            readingIds := []
            role :=
              "An outsider's report about devotion under threat provides context for costly \
               disclosure. The text gives no value for either publication rate."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.JOSEPHUS.ANT.20.200"
            readingIds := []
            role := "Provides an uncontested first-century non-Christian report of the judicial execution of James, brother of Jesus, anchoring historical testimony under lethal cost."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.TERTULLIAN.APOL"
            readingIds := []
            role := "Documents Roman provincial trial procedures and martyr witness under persecution ('semen est sanguis Christianorum') in late second-century testimony."
            kind := .textualWitness } ]
      formalStatement :=
        "For target confidence a, authentic publication probability T and fabricated publication \
         probability F, the posterior exceeds a exactly when the prior exceeds a*F / ((1 - a)*T + \
         a*F)."
      boundaryNote :=
        "The target is in [0, 1), T is positive and the publication has positive mixture \
         probability. Personal cost enters through the two publication rates."
      flipsUnderReadings := [] }
  , { id := "K.HIS.010"
      domain := .historyAndCanon
      title := "Hume's threshold for a posterior majority"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment.hume_positive_prior_threshold
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.1COR.15.3-8"
            readingIds :=
              [ "R.ER.1COR15.EARLY_EYEWITNESS_TRADITION"
              , "R.ER.1COR15.VISIONARY_APPEARANCE_MODEL"
              , "R.PHIL.PLW009.R1"
              , "R.PHIL.PLW009.R2" ]
            role :=
              "The competing readings motivate different report likelihoods for the appearance \
               testimony."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role :=
              "Supplies the prior and likelihood interpretation for the odds comparison."
            kind := .formalPremise } ]
      formalStatement :=
        "For positive prior p and a report of positive mixture probability, posterior odds exceed \
         one exactly when the extended nonnegative likelihood ratio a/b exceeds (1 - p)/p."
      boundaryNote :=
        "Here a and b are report probabilities under the event and its alternative. Extended \
         division includes the case b = 0 when the report has positive probability under the \
         event."
      flipsUnderReadings := ["R.PHIL.PLW009.R1", "R.PHIL.PLW009.R2"] }
  , { id := "K.HIS.011"
      domain := .historyAndCanon
      title := "Exactly which priors permit a fallible report to reach majority"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment.positive_prior_iff_attainable_majority
      dependsOn := ["K.HIS.010"]
      sourceBindings :=
        [ { sourceId := "SRC.HIS.CREED.1COR15"
            readingIds := ["R.HIS.CREED15.BODILY_RESURRECTION", "R.HIS.CREED15.BEREAVEMENT_VISION"]
            role :=
              "These readings distinguish candidate accounts of the formula. The constructed \
               likelihoods are independent of its historical calibration."
            kind := .textualWitness } ]
      formalStatement :=
        "A prior p is positive exactly when some report has both conditional probabilities strictly \
         between zero and one, positive mixture mass, likelihood ratio 1/p and posterior odds above \
         one."
      boundaryNote :=
        "The report probabilities are chosen for the given prior. One witness takes the event \
         likelihood to be 1/2 and the alternative likelihood to be p/2."
      flipsUnderReadings := [] }
  , { id := "K.HIS.012"
      domain := .historyAndCanon
      title := "When a historical record changes the winning account"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.HistoryTestimonyAndWorldviewSelection.DisciplinedHistoricalWorldviewTheorem
      dependsOn := ["K.WVA.003"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role :=
              "The extra code length e supplies the factor 2^e in the posterior and \
               minimum-description-length comparisons."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "Positive latent copying changes the independence premise for multiplying report \
               likelihoods."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.SUETONIUS.CLAUD.25.4"
            readingIds := []
            role := "Supplies an independent second-century Roman imperial notice of Claudius's c. 49 CE edict concerning 'Chrestus' for testing multi-source historical independence."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.MARA.SARAPION"
            readingIds := []
            role := "Supplies a contested-date Syriac Stoic witness to the 'wise king of the Jews' illustrating how transmission bounds enter multi-source historical dossier weights."
            kind := .textualWitness } ]
      formalStatement :=
        "Duplicate citations preserve the evidence event. Conditional on independence of the distinct \
         source events under both account laws, the joint likelihood ratio L is the product of their \
         individual ratios. The posterior odds are L / 2^e. The first account beats the second exactly \
         when L > 2^e, the same threshold for a shorter total description. It both beats the second \
         and uniquely maximizes the weighted score exactly when it clears that threshold and its \
         weighted historical gain exceeds every competitor's other-criteria deficit."
      boundaryNote :=
        "The code lengths are k + e and k. With latent copying, the joint event must be evaluated \
         under each law. Distinct source labels alone do not justify the product. The optimality test \
         uses the supplied candidate family, fit cutoff, scoring functions and strictly positive \
         weights."
      flipsUnderReadings := ["R.PREM.EPIST.LATENT_COPY_MIX"] }

  -- Christology and grace
  , { id := "K.CHR.001"
      domain := .christologyAndGrace
      title := "Knowledge and mortality qualified by nature"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.IncarnationTwoNaturesLogicalConsistency.Frame.qualified_predications
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.MATT.11.27"
            readingIds :=
              [ "R.GA.MATT11.27.UNIQUE_FILIAL_KNOWLEDGE"
              , "R.GA.MATT11.27.ENTRUSTED_REVELATION" ]
            role :=
              "Matthew uses ἐπιγινώσκει for both Father and Son. The readings differ over the \
               relationship between reciprocal knowledge and what the Father entrusts to the Son."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PHIL.2.5-11"
            readingIds :=
              [ "R.ER.PHIL2.PREEXISTENT_IDENTITY"
              , "R.ER.PHIL2.ADAM_EXALTATION"
              , "R.ER.PHIL2.KENOTIC_RELATIONAL" ]
            role :=
              "The hymn connects the servant's condition and death with exaltation. Its readings \
               differ over preexistence and the exercise of prerogatives."
            kind := .textualWitness } ]
      formalStatement :=
        "For any person who realizes both profiles, omniscience and immortality hold through the \
         divine nature. Through the human nature both predicates are false, knowledge is finite and \
         grows, and the person undergoes suffering and death."
      boundaryNote :=
        "Realization requires one bearer of both profiles. In the concrete human profile, knowledge \
         at t is a strict subset of knowledge at u exactly when t < u and t < delay + 1."
      flipsUnderReadings := [] }
  , { id := "K.CHR.002"
      domain := .christologyAndGrace
      title := "One bearer realizes two distinct natures"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.IncarnationTwoNaturesLogicalConsistency.chalcedonian_logical_consistency
      dependsOn := ["K.CHR.001"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.1.1-18"
            readingIds :=
              [ "R.GA.JOHN1.CREATOR_LOGOS"
              , "R.GA.JOHN1.COMMISSIONED_AGENT"
              , "R.GA.JOHN1.IMPERSONAL_WISDOM" ]
            role :=
              "The subject of ὁ λόγος σὰρξ ἐγένετο is the Word. The readings identify the Word as \
               Creator, commissioned agent or personified Wisdom."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.NICAEA.325"
            readingIds := ["R.HIS.NICAEA.EXPLICIT_ONTOLOGY", "R.HIS.NICAEA.HELLENISTIC_ESCALATION"]
            role :=
              "The creed calls the Son ὁμοούσιον τῷ πατρί. The readings differ on the relation of \
               consubstantiality to earlier testimony."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.CHALCEDON.451"
            readingIds :=
              [ "R.HIS.CHALCEDON.NON_CONTRADICTORY_BOUNDS"
              , "R.HIS.CHALCEDON.DUAL_PREDICATION_TENSION" ]
            role :=
              "Chalcedon speaks of one and the same Christ ἐν δύο φύσεσιν. The readings differ over \
               what this qualification resolves."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.ATHANASIUS.DEINC"
            readingIds := []
            role := "Connects the divine Logos taking a mortal body to restoration of incorruptibility in pre-Chalcedonian Nicene Christology (De Incarnatione 54.3)."
            kind := .textualWitness } ]
      formalStatement :=
        "For every delay, Christ uniquely realizes both profiles in the incarnation model. He is \
         omniscient and immortal through the divine nature, and through the human nature has finite \
         growing knowledge, suffers and dies. No predicate and its negation hold through the same \
         nature. Neither collapse nor division holds."
      boundaryNote :=
        "This is a model with two nature indices, one bearer and explicitly specified knowledge and \
         bodily histories. It establishes consistency for those predicates and that qualification \
         rule."
      flipsUnderReadings := [] }
  , { id := "K.CHR.003"
      domain := .christologyAndGrace
      title := "Collapsing the nature indices loses the human profile"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.IncarnationTwoNaturesLogicalConsistency.collapsed_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.PHIL.2.5-11"
            readingIds :=
              [ "R.ER.PHIL2.PREEXISTENT_IDENTITY"
              , "R.ER.PHIL2.ADAM_EXALTATION"
              , "R.ER.PHIL2.KENOTIC_RELATIONAL" ]
            role :=
              "Taking μορφὴν δούλου and undergoing death supply human predicates whose realization \
               the collapsed frame tests."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.CHALCEDON.451"
            readingIds :=
              [ "R.HIS.CHALCEDON.NON_CONTRADICTORY_BOUNDS"
              , "R.HIS.CHALCEDON.DUAL_PREDICATION_TENSION" ]
            role :=
              "The prohibition of confusion provides the comparison for the one-index model."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.GREGORYNAZ.OR"
            readingIds := ["R.HISX.GREGORYNAZ.OR.FULL_ASSUMPTION",
           "R.HISX.GREGORYNAZ.OR.SCOPE_OF_ASSUMPTION"]
            role := "Articulates the patristic maxim 'the unassumed is unhealed' against Apollinarian collapse of Christ's complete human nature (Ep. 101.32)."
            kind := .textualWitness } ]
      formalStatement :=
        "In the collapsed frame the divine and human indices coincide, their bearers agree, and \
         Christ has the divine nature through that index. The frame is incomplete. No person has a \
         human nature through any index, and nobody realizes both profiles."
      boundaryNote :=
        "The model has a single nature index and assigns it the divine profile. The failure follows \
         from this particular identification of profiles."
      flipsUnderReadings := [] }
  , { id := "K.CHR.004"
      domain := .christologyAndGrace
      title := "Complete profiles can belong to different bearers"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.IncarnationTwoNaturesLogicalConsistency.divided_countermodel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.HEB.1.1-4"
            readingIds := ["R.ER.HEB1.ONTOLOGICAL_RADIANCE", "R.ER.HEB1.APPOINTED_EXALTED_HEIR"]
            role :=
              "Hebrews calls the Son ἀπαύγασμα and κληρονόμον. The readings differ over the \
               relation between radiance and appointed heirship."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.CHALCEDON.451"
            readingIds :=
              [ "R.HIS.CHALCEDON.NON_CONTRADICTORY_BOUNDS"
              , "R.HIS.CHALCEDON.DUAL_PREDICATION_TENSION" ]
            role :=
              "Its one-person language supplies the unity condition that the divided frame \
               violates."
            kind := .textualWitness } ]
      formalStatement :=
        "For every delay, the divided frame has complete divine and human profiles and distinct \
         nature indices. It exhibits a split, and no person realizes both profiles."
      boundaryNote :=
        "The divided construction assigns the divine profile to Christ and the human profile to a \
         different person. Completeness checks each profile independently of its bearer."
      flipsUnderReadings := [] }
  , { id := "K.CHR.005"
      domain := .christologyAndGrace
      title := "A repair confined to one of four wounds leaves three"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.AtonementModelsComparativeTaxonomy.single_dimension_incompleteness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.MARK.10.45"
            readingIds :=
              [ "R.GA.MARK10.45.REPRESENTATIVE_RANSOM"
              , "R.GA.MARK10.45.SERVANT_COMMISSION"
              , "R.GA.MARK10.45.DIVINE_REDEMPTIVE_PREROGATIVE" ]
            role :=
              "The readings of λύτρον ἀντὶ πολλῶν differ on what the Son's self-gift accomplishes \
               and in whose authority."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.ISA.53.3-12"
            readingIds :=
              [ "R.OT.ISA.53.3-12.BURDEN_BEARING"
              , "R.OT.ISA.53.3-12.CORPORATE_SERVANT"
              , "R.OT.ISA.53.3-12.MESSIANIC_SERVANT" ]
            role :=
              "The servant's suffering and the speakers' welfare motivate several dimensions of \
               repair. The four-type partition is part of the formal model."
            kind := .textualWitness } ]
      formalStatement :=
        "If a record documents all four wounds and an intervention can change only the evidence for \
         one of them, exactly three wound types lie outside its scope. Each remains documented and \
         unaddressed, so the resulting record is incomplete."
      boundaryNote :=
        "The four types are bondage, alienation, guilt and covenant fracture. Confinement requires \
         equality of the evidence outside the chosen type for every input record."
      flipsUnderReadings := [] }
  , { id := "K.CHR.006"
      domain := .christologyAndGrace
      title := "Victory over bondage alone leaves three wounds"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.christus_victor_countermodel
      dependsOn := ["K.CHR.005"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.CR.HEB.2.9-18"
            readingIds :=
              [ "R.CR.HEB2.INCARNATIONAL_SOLIDARITY_HORRORS"
              , "R.CR.HEB2.UNIVERSAL_TASTING_OF_DEATH"
              , "R.CR.HEB2.COVENANTAL_SONS_SCOPE" ]
            role :=
              "The release of those held in δουλείας through fear of death anchors the liberation \
               motif. The readings differ on whom the death benefits."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.MARK.10.45"
            readingIds := ["R.GA.MARK10.45.REPRESENTATIVE_RANSOM", "R.GA.MARK10.45.SERVANT_COMMISSION"]
            role :=
              "Ransom and service offer distinct emphases for the release modeled here."
            kind := .textualWitness } ]
      formalStatement :=
        "In the constructed case the bondage-only course repairs bondage. Alienation, guilt and \
         covenant fracture are exactly the remaining three wound types, and each is still \
         documented and unaddressed."
      boundaryNote :=
        "Bondage repair here means the active routes are disjoint from the hazardous routes. The \
         one-step course overwrites only the bondage evidence."
      flipsUnderReadings := [] }
  , { id := "K.CHR.007"
      domain := .christologyAndGrace
      title := "Healing alienation alone leaves three wounds"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.healing_exemplar_countermodel
      dependsOn := ["K.CHR.005"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.CR.1PET.2.21-25"
            readingIds := ["R.CR.1PET2.NON_RETALIATORY_FIDELITY"]
            role :=
              "The text calls Christ's conduct an example, ὑπογραμμὸν, for others to follow under \
               suffering."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.ISA.53.3-12"
            readingIds :=
              [ "R.OT.ISA.53.3-12.BURDEN_BEARING"
              , "R.OT.ISA.53.3-12.CORPORATE_SERVANT"
              , "R.OT.ISA.53.3-12.MESSIANIC_SERVANT" ]
            role :=
              "The servant's wounds and the speakers' healing anchor the healing motif across the \
               proposed identifications of the servant."
            kind := .textualWitness } ]
      formalStatement :=
        "In the constructed case the alienation-only course repairs alienation. Bondage, guilt and \
         covenant fracture are exactly the remaining three wound types, and each is still \
         documented and unaddressed."
      boundaryNote :=
        "Alienation repair requires a dated accepted entry, a record extending the opening history \
         and a burden below its opening level. The example applies that remedy to one coordinate."
      flipsUnderReadings := [] }
  , { id := "K.CHR.008"
      domain := .christologyAndGrace
      title := "Satisfaction of the charge alone leaves three wounds"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.substitutionary_satisfaction_countermodel
      dependsOn := ["K.CHR.005"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.ISA.53.3-12"
            readingIds :=
              [ "R.OT.ISA.53.3-12.BURDEN_BEARING"
              , "R.OT.ISA.53.3-12.CORPORATE_SERVANT"
              , "R.OT.ISA.53.3-12.MESSIANIC_SERVANT"
              , "R.PHIL.SC004.R2" ]
            role :=
              "The Hebrew servant passage anchors burden bearing and its disputed bearer."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.1JOHN.2.2"
            readingIds :=
              [ "R.CR.1JOHN2.2.EXPIATION_VS_PROPITIATION"
              , "R.CR.1JOHN2.2.UNIVERSAL_ATONEMENT_SCOPE"
              , "R.CR.1JOHN2.2.DEFINITE_GLOBAL_ELECT" ]
            role :=
              "The term ἱλασμός raises the question of expiation or propitiation. The readings also \
               differ on whose sins the atonement covers."
            kind := .textualWitness } ]
      formalStatement :=
        "In the constructed case the guilt-only course repairs guilt. Bondage, alienation and \
         covenant fracture are exactly the remaining three wound types, and each is still \
         documented and unaddressed."
      boundaryNote :=
        "Guilt repair requires truthful condemnation and sufficient posted surety plus remission to \
         cover the charge. This course changes only the guilt record."
      flipsUnderReadings := ["R.PHIL.SC004.R2"] }
  , { id := "K.CHR.009"
      domain := .christologyAndGrace
      title := "A shortest complete course repairs all four wounds"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.AtonementModelsComparativeTaxonomy.Incident.integrated_synthesis_minimal
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := ["R.ER.COL1.COSMIC_RESTORATION", "R.ER.COL1.PACIFICATION_ORDER"]
            role :=
              "The scope of ἀποκαταλλάξαι τὰ πάντα, to reconcile all things, differs between the \
               restorative and pacification readings."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.JER.31.31-34"
            readingIds := ["R.OTWP.JER31.INTERNALIZED_COVENANT_RENEWAL"]
            role :=
              "The new covenant links internal renewal and pardon, two concerns represented in the \
               integrated course."
            kind := .textualWitness } ]
      formalStatement :=
        "The injured record documents every wound. The four-step synthesis produces a complete \
         record, every complete plan using these remedies has at least four steps, and both the \
         initial and final records are realizable."
      boundaryNote :=
        "One step selects one wound type and installs its prescribed remedy. Minimality counts \
         steps in this course language. Realizability is proved for its two endpoints."
      flipsUnderReadings := [] }
  , { id := "K.CHR.010"
      domain := .christologyAndGrace
      title := "Enabling care expands the set of authentic choices"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.GraceFreedomAndNonCoercivePersuasion.enabling_grace_expands_freedom
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.6.37-44"
            readingIds :=
              [ "R.GA.JOHN6.44.ENABLING_GRACE"
              , "R.GA.JOHN6.44.EFFECTUAL_DRAWING"
              , "R.PHIL.SC013.R2" ]
            role :=
              "The readings differ over whether the Father's drawing, ἑλκύσῃ αὐτόν, enables \
               resistible assent or secures its outcome."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.REV.3.19-20"
            readingIds :=
              [ "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
              , "R.CR.REV3.ECCLESIAL_RENEWAL_SPECIFIC" ]
            role :=
              "The invitation at the door anchors the response imagery and the question of its \
               ecclesial scope."
            kind := .textualWitness } ]
      formalStatement :=
        "Under the enabling-grace conditions, care preserves the menu, clears distortion and lowers \
         bondage for some menu action. The authentic choices form a strict superset with greater \
         cardinality, assent and refusal are both open, and agreement is free exactly when assent \
         is chosen."
      boundaryNote :=
        "Assent and refusal must both be available and affordable after care, refusal must be free \
         of reprisals, and care must make a previously unaffordable protected action affordable."
      flipsUnderReadings := ["R.PHIL.SC013.R2"] }
  , { id := "K.CHR.011"
      domain := .christologyAndGrace
      title := "A forced menu prevents free agreement"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.GraceFreedomAndNonCoercivePersuasion.override_restricts_menu
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.8.31-32"
            readingIds :=
              [ "R.GA.JOHN8.32.DISCIPLESHIP_FREEDOM"
              , "R.GA.JOHN8.32.TRUTHFUL_WITNESS_EXTENSION" ]
            role :=
              "The saying ἡ ἀλήθεια ἐλευθερώσει ὑμᾶς links truth and freedom. The readings concern \
               discipleship and its extension to truthful witness."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.REV.3.19-20"
            readingIds :=
              [ "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION"
              , "R.CR.REV3.ECCLESIAL_RENEWAL_SPECIFIC" ]
            role :=
              "Opening the door supplies the responsive act whose availability is tested by the \
               forced-menu example."
            kind := .textualWitness } ]
      formalStatement :=
        "If assent and refusal are both on the initial menu, forcing any available target strictly \
         shrinks the menu. Every remaining authentic action equals the target, the two responses \
         cease to be jointly open, and no choice yields free agreement."
      boundaryNote :=
        "Force replaces the menu by a singleton. Deception has a different mechanism in this model. \
         It increases distortion while preserving the menu, and its false message also precludes \
         free agreement."
      flipsUnderReadings := [] }
  , { id := "K.CHR.012"
      domain := .christologyAndGrace
      title := "A fixed valuation can distinguish a free petition from silence"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.PrayerPetitionAndProvidentialInteraction.nonCapriciousResponsiveness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.CR.HEB.5.7-9"
            readingIds :=
              [ "R.CR.HEB5.REVERENT_SUBMISSION_RESURRECTION"
              , "R.CR.HEB5.DELIVERED_FROM_DREAD" ]
            role :=
              "The term εἰσακουσθεὶς describes the petitioner as heard. The readings interpret the \
               answer as resurrection or deliverance from dread."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.PROV.16.9"
            readingIds :=
              [ "R.OTWP.PROV16.PROVIDENTIAL_CONCURRENCE"
              , "R.OTWP.PROV16.SOVEREIGN_OVERRIDE_PLANS" ]
            role :=
              "The readings distinguish providential guidance from unilateral determination of the \
               outcome."
            kind := .textualWitness } ]
      formalStatement :=
        "For each in-range valuation and world there exists an omniscient good agent who grants a \
         free petition and withholds under silence or an unfree petition. A free grant has greater \
         value than a silent grant. Knowledge is stable across dates, and every good agent with \
         that valuation has the same response rule."
      boundaryNote :=
        "Benefit must lie strictly between the negative partnership value and the intrusion cost. \
         Goodness means choosing an optimal reply in each petition state. The uniqueness concerns \
         the response rule."
      flipsUnderReadings := [] }
  , { id := "K.CHR.013"
      domain := .christologyAndGrace
      title := "What separates the Creator and commissioned-agent readings"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds.covenantal_rival_cancellation_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.1.1-18"
            readingIds :=
              [ "R.GA.JOHN1.CREATOR_LOGOS"
              , "R.GA.JOHN1.COMMISSIONED_AGENT"
              , "R.PHIL.CG005.R1"
              , "R.PHIL.CG005.R2" ]
            role :=
              "The rival readings directly supply the identity alternatives for the reported act."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"]
            role :=
              "Creation through the bearer supplies a second textual instance of the identification \
               question."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.DEUT.6.4-5"
            readingIds := ["R.OT.DEUT.6.4-5.UNITY", "R.OT.DEUT.6.4-5.EXCLUSIVE_LOYALTY"]
            role :=
              "The unity and exclusive-loyalty readings of אֶחָד frame what the rival accounts can \
               share about the one Creator."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
            readingIds := ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
            role :=
              "Weak or copied reports can leave the model below the reporting margin. With equal \
               priors and shared background, a conditional identification ratio below one favors the \
               agent and a ratio of one gives a tie."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role :=
              "This reading supplies a dossier whose factor clears the specified bit-penalty \
               margin."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role :=
              "A longer creator code reduces the creator's prior odds."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.SIGNED_CODE_NEUTRALITY"
            readingIds := ["R.PREM.H3.CREATOR_SHORTER_BITS"]
            role :=
              "A shorter creator code raises the creator's prior odds."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.PHILO.DEOP"
            readingIds := ["R.HIS.PHILO.MEDIATING_INSTRUMENT",
           "R.HIS.PHILO.INCARNATIONAL_RUPTURE"]
            role := "Supplies the primary Second-Temple Hellenistic Jewish Logos comparator separating an incorporeal mediating instrument from incarnational Creator identity."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.PS.SOL.17"
            readingIds := ["R.HISX.PS.SOL.17.DAVIDIC_COMMISSION"]
            role := "Supplies a Second-Temple Jewish baseline distinguishing God who raises up the Davidic messiah from the commissioned king himself."
            kind := .textualWitness } ]
      formalStatement :=
        "Assume equal prior odds and identical positive forecasts for the shared background. Then the \
         creator posterior exceeds m times the agent posterior exactly when the conditional \
         identification ratio exceeds m."
      boundaryNote :=
        "The two identification forecasts may differ or coincide. With the shared background and equal \
         priors, equal identification likelihoods give a tie. Unequal code lengths change the prior \
         odds and rescale the identification threshold."
      flipsUnderReadings :=
        [ "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
        , "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
        , "R.PREM.H3.INCARNATION_PENALTY_BITS"
        , "R.PREM.H3.CREATOR_SHORTER_BITS"
        , "R.PHIL.CG005.R1"
        , "R.PHIL.CG005.R2" ] }
  , { id := "K.CHR.014"
      domain := .christologyAndGrace
      title := "Selective preservation bounds the weight of a surviving report"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds.selective_archive_likelihood_bounds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.20.1-31"
            readingIds := ["R.GA.JOHN20.SIGNS_ELICIT_BELIEF", "R.GA.JOHN20.SIGNS_SUSTAIN_BELIEF"]
            role :=
              "John's ταῦτα δὲ γέγραπται introduces the purpose of the selected signs. The readings \
               differ on whether they elicit or sustain belief."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.PLINY.EP.10.96"
            readingIds := ["R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.EXALTED_AGENT"]
            role :=
              "The surviving description of worship supplies a contested Christological report. The \
               retention bounds remain parameters."
            kind := .textualWitness } ]
      formalStatement :=
        "Let A be the likelihood ratio for a favorable report that is retained. If the ratio of \
         retention probabilities conditional on a favorable report lies in [l, u] with l > 0, the \
         original favorable-report likelihood ratio lies in [A/u, A/l]."
      boundaryNote :=
        "Two probability laws and a measurable report event are given. The bounds require \
         information about retention under both laws. With unconstrained retention, even the same \
         visible archive can conceal original ratios on opposite sides of one."
      flipsUnderReadings := [] }

  -- Suffering and hiddenness
  , { id := "K.SUF.001"
      domain := .sufferingAndHiddenness
      title := "Privation requires a positive capacity for the good"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.GoodPrivationAndSuffering.privation_requires_primaryGood
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HIS.GREGORYNYSSA.DEANIMA"
            readingIds := ["R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION"]
            role :=
              "Gregory's account supplies the privation question. The formal implication concerns \
               capacity at the site of the shortfall."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.ROM.8.18-25"
            readingIds :=
              [ "R.ER.ROM8.ADAMIC_FALL_SUBJECTION"
              , "R.ER.ROM8.PREHUMAN_TELEOLOGICAL"
              , "R.ER.ROM8.HUMAN_AGENT_SUBJECTOR" ]
            role :=
              "Creation's groaning anchors the question of creaturely loss across the competing \
               readings of its subjection."
            kind := .textualWitness } ]
      formalStatement :=
        "In a profile with grounded norms, a shortfall in a given subject and aspect entails \
         strictly positive capacity in that same subject and aspect."
      boundaryNote :=
        "Realization is nonnegative. A privation means realized amount < due amount, and grounded \
         norms require due amount ≤ capacity for each subject and aspect."
      flipsUnderReadings := [] }
  , { id := "K.SUF.002"
      domain := .sufferingAndHiddenness
      title := "A due amount above capacity can create an artificial shortfall"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.GoodPrivationAndSuffering.ungrounded_standard_can_impute_damage
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.JOB.38.1-42.6"
            readingIds :=
              [ "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT"
              , "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN" ]
            role :=
              "The readings frame the question of what standard an observer can infer about a \
               creature."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.NOCICEPTION.SNEDDON"
            readingIds :=
              [ "R.EMP.NOCICEPTION.AFFECTIVE_PAIN_EVIDENCE"
              , "R.EMP.NOCICEPTION.REFLEX_THRESHOLD_CAUTION" ]
            role :=
              "The competing interpretations concern evidence for actual sentient capacity, a \
               quantity fixed by stipulation in the countermodel."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "There exists a profile with one subject and one aspect in which the norms are ungrounded, \
         a privation is recorded, and no subject or aspect has positive capacity."
      boundaryNote :=
        "The witness sets capacity and realization to zero and the due amount to one. The entire \
         shortfall comes from the stipulated standard."
      flipsUnderReadings := [] }
  , { id := "K.SUF.003"
      domain := .sufferingAndHiddenness
      title := "An observed horror halves the odds in a worked example"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.GoodPrivationAndSuffering.compatible_horror_halves_odds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.ROM.8.18-25"
            readingIds :=
              [ "R.ER.ROM8.ADAMIC_FALL_SUBJECTION"
              , "R.ER.ROM8.PREHUMAN_TELEOLOGICAL"
              , "R.PHIL.FS011.R1" ]
            role :=
              "Creation groans in expectation of release. The passage informs the interpretation of suffering observed before the review horizon. The numerical forecasts come from the model."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.JOB.38.1-42.6"
            readingIds :=
              [ "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT"
              , "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN" ]
            role :=
              "The animal-world discourse gives context for assessing creaturely loss under a \
               design hypothesis."
            kind := .textualWitness } ]
      formalStatement :=
        "The animal trace is classified as uncompensated horror at review. That outcome has \
         probability 1/8 under the design forecast and 1/4 under the rival. The Bayes factor is \
         1/2, taking the design odds from 4 to 2."
      boundaryNote :=
        "Both forecasts set incidence to 1/2. Conditional redress probabilities are 3/4 and 1/2, \
         respectively, and the design prior is 4/5. The classification uses the specified review \
         window."
      flipsUnderReadings := ["R.PHIL.FS011.R1"] }
  , { id := "K.SUF.004"
      domain := .sufferingAndHiddenness
      title := "Guaranteed redress excludes uncompensated horror at review"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.GoodPrivationAndSuffering.guaranteed_redress_excludes_uncompensated
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.REV.21.1-8"
            readingIds := ["R.ER.REV21.COSMIC_RENEWAL_BOUNDARY"]
            role :=
              "The abolition of grief is attached to the renewal vision. Applying it to a measured \
               outcome requires specifying the horizon."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.PS.88.1-18"
            readingIds := ["R.OT.PS.88.1-18.UNRESOLVED_LAMENT"]
            role :=
              "The lament's unresolved ending anchors the distinction between the observation date \
               and a later claim about relief."
            kind := .textualWitness } ]
      formalStatement :=
        "If a design forecast gives redress conditional on horror probability one and a rival gives \
         uncompensated horror positive mass, the design gives uncompensated horror zero mass. Only \
         the rival supports that outcome and the finite Bayes factor is zero."
      boundaryNote :=
        "The guarantee must concern the protocol's own review horizon. A promise about a later date \
         supplies no probability-one premise for this review."
      flipsUnderReadings := [] }
  , { id := "K.SUF.005"
      domain := .sufferingAndHiddenness
      title := "Uncompensated horror can count against a forecast that allows it"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.GoodPrivationAndSuffering.honestEvidentialCost
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.PS.88.1-18"
            readingIds := ["R.OT.PS.88.1-18.UNRESOLVED_LAMENT"]
            role :=
              "The unresolved report supplies the lament setting for an outstanding deficit at \
               review."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.JOB.38.1-42.6"
            readingIds :=
              [ "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT"
              , "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN" ]
            role :=
              "The readings bear on whether the comparative forecasts can be justified. Their \
               values are premises of this inequality."
            kind := .textualWitness } ]
      formalStatement :=
        "Under the stated incidence and redress comparisons, a covered trace crossing the acute \
         threshold with a remaining deficit is classified as uncompensated horror. Its design \
         probability is positive, its Bayes factor is strictly between zero and one, its log \
         likelihood ratio is negative and the posterior odds fall below the prior odds."
      boundaryNote :=
        "Acute burden minus baseline must reach the threshold and review burden must exceed \
         baseline. Design incidence is positive and at most the rival's. Design redress given \
         horror exceeds the rival's and is below one. The prior is strictly between zero and one."
      flipsUnderReadings := [] }
  , { id := "K.SUF.006"
      domain := .sufferingAndHiddenness
      title := "The same public signals can accompany truth or falsehood"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TruthEncounterAndEpistemicLight.no_signal_classifier_decides_truth
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.1COR.13.12"
            readingIds := ["R.ER.1COR13.PARTIAL_HUMILITY"]
            role :=
              "The passage supplies the theme of partial knowledge in assessing present \
               understanding."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.1JOHN.4.1-6"
            readingIds := ["R.ER.1JOHN4.INCARNATIONAL_EPISTEMIC_TEST"]
            role :=
              "Testing a substantive confession illustrates the distinction between a claim's \
               content and its public reception."
            kind := .thematicParallel } ]
      formalStatement :=
        "No predicate on the five surrogate signals can correctly classify objective truth for \
         every presentation and every world in the Boolean-world model."
      boundaryNote :=
        "The inputs are social consensus, aesthetic force, emotional intensity, internal coherence \
         and institutional confidence. Every Boolean signal profile has a presentation whose claim \
         holds in one world and fails in the other."
      flipsUnderReadings := [] }
  , { id := "K.SUF.007"
      domain := .sufferingAndHiddenness
      title := "Absent or impaired testimony precludes knowing refusal"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.TruthEncounterAndEpistemicLight.absent_or_impaired_witness_precludes_knowing_refusal
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.ISA.45.15"
            readingIds := ["R.OT.ISA.45.15.HIDDEN_SAVIOR"]
            role :=
              "אֵל מִסְתַּתֵּר names a God who hides. It supplies the textual question of access to \
               a recognizable witness."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.ROM.1.18-25"
            readingIds := ["R.ER.ROM1.ACCESSIBLE_SIGNAL", "R.ER.ROM1.NON_COERCIVE_GAP"]
            role :=
              "These readings differ over the accessibility of the encounter needed for culpable \
               suppression."
            kind := .textualWitness } ]
      formalStatement :=
        "If no witness was heard or every heard witness is non-intact, no personal response counts \
         as culpable knowing refusal in that encounter."
      boundaryNote :=
        "Knowing refusal requires an adequate encounter, explicit recognition and a refusal. \
         Hearing one intact witness removes the stated obstruction. The remaining requirements of \
         adequacy and recognition still apply."
      flipsUnderReadings := [] }
  , { id := "K.SUF.008"
      domain := .sufferingAndHiddenness
      title := "Observing a registered and verified falsifier sets confidence to zero"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.TruthEncounterAndEpistemicLight.observing_registered_falsifier_retires_claim
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.DEUT.19.15-21"
            readingIds := ["R.OT.DEUT.19.15-21.INQUIRY", "R.OT.DEUT.19.15-21.CORROBORATION"]
            role :=
              "The inquiry and corroboration readings motivate verifying a finding before using \
               it."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.1JOHN.4.1-6"
            readingIds := ["R.ER.1JOHN4.INCARNATIONAL_EPISTEMIC_TEST"]
            role :=
              "The text supplies a proposed substantive test. The inquiry model treats the choice \
               of falsifiers as an input."
            kind := .textualWitness } ]
      formalStatement :=
        "For any evidence audit, observing a finding that is both a registered falsifier and \
         independently confirmed sets the inquiry's confidence to zero."
      boundaryNote :=
        "Retirement is a rule about confidence. An inference to falsehood additionally requires \
         sound registration, meaning the registered findings are impossible in every world where \
         the claim holds, and facts compatible with the world being assessed."
      flipsUnderReadings := [] }
  , { id := "K.SUF.009"
      domain := .sufferingAndHiddenness
      title := "Commitment persists as confidence falls"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TruthEncounterAndEpistemicLight.committed_trust_with_adverse_evidence_and_doubt
      dependsOn := ["K.SUF.008"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.WP.JOB.13.15"
            readingIds := ["R.OTWP.JOB13.QERE_DEFIANT_TRUST", "R.OTWP.JOB13.KETIV_DESPERATE_LITIGATION"]
            role :=
              "The two Hebrew readings offer distinct interpretations of commitment voiced under \
               adverse circumstances."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.PS.88.1-18"
            readingIds := ["R.OT.PS.88.1-18.UNRESOLVED_LAMENT"]
            role :=
              "Address continues through a lament with no reported resolution."
            kind := .textualWitness } ]
      formalStatement :=
        "In the pressure-drop inquiry, commitment persists, an objection stays open and an adverse \
         finding is recorded. Confidence falls from 9/10 to 3/5 without triggering retirement. The \
         pooled rate is 4/5, the two conditional forecasts beat every common forecast on audit \
         loss, and a verified broken seal sets confidence to zero."
      boundaryNote :=
        "These values belong to the specified audit, with 3 positive and 2 negative marked cases \
         and 9 positive and 1 negative unmarked case. A pressure drop and a broken seal play \
         different evidential roles."
      flipsUnderReadings := [] }
  , { id := "K.SUF.010"
      domain := .sufferingAndHiddenness
      title := "An unsound falsifier can retire a true claim"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TruthEncounterAndEpistemicLight.unsound_registration_can_retire_truth
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.1JOHN.4.1-6"
            readingIds := ["R.ER.1JOHN4.INCARNATIONAL_EPISTEMIC_TEST"]
            role :=
              "Applying a test requires deciding which finding actually excludes the proposition \
               being tested."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.JOB.38.1-42.6"
            readingIds := ["R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT"]
            role :=
              "The epistemic-limit reading supplies the question of whether an observed difficulty \
               warrants a proposed refutation."
            kind := .textualWitness } ]
      formalStatement :=
        "There exist an inquiry, a Boolean world and a verified finding that triggers retirement \
         while the claim is true in that world. Registration is unsound and confidence under the \
         example audit is zero."
      boundaryNote :=
        "The confirmed finding is possible in the very world where the claim holds. Verification of \
         the finding therefore leaves open the separate question of whether it excludes the claim."
      flipsUnderReadings := [] }

  -- Identity and finality
  , { id := "K.FIN.001"
      domain := .identityAndFinality
      title := "A split rules out a warranted return for the original"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.NewCreationResurrectionAndContinuity.Passage.split_prevents_return
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY", "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role :=
              "These are competing criteria for personal identity. The passage model tracks the \
               numerical bearer."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.1COR.15.35-54"
            readingIds :=
              [ "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
              , "R.ER.1COR15.PNEUMATIC_SUBSTANCE_MODEL" ]
            role :=
              "The contrast between σῶμα ψυχικόν and σῶμα πνευματικόν raises the question of \
               continuity through transformation."
            kind := .textualWitness } ]
      formalStatement :=
        "If traces departing from one person arrive at two distinct successors, there is no \
         successor to whom that person has a warranted return."
      boundaryNote :=
        "A warranted return requires nonempty, equal departing and arriving trace sets with \
         transmission of every departing trace. Each trace can arrive at only one successor. A \
         qualitative identity test requires its own match and does not enforce equality of transmitted \
         trace sets."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }
  , { id := "K.FIN.002"
      domain := .identityAndFinality
      title := "A fusion rules out a warranted return to the merged successor"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.NewCreationResurrectionAndContinuity.Passage.fusion_prevents_return
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY", "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role :=
              "The disagreement concerns whether resemblance can substitute for continuity with a \
               particular predecessor."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.EZEK.18.4-20"
            readingIds := ["R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY"]
            role :=
              "The assignment of liability to the actor motivates distinguishing the original \
               bearers."
            kind := .textualWitness } ]
      formalStatement :=
        "If traces from two distinct predecessors arrive at one successor, there is no predecessor \
         whose return to that successor is warranted."
      boundaryNote :=
        "Each trace belongs to only one departing person. Equality of the entire departing and \
         arriving trace sets would identify the two predecessors. A qualitative identity test requires \
         its own match and does not enforce equality of transmitted trace sets."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }
  , { id := "K.FIN.003"
      domain := .identityAndFinality
      title := "A warranted return spans an unoccupied interval"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.NewCreationResurrectionAndContinuity.Passage.embodied_return_across_gap
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.1COR.15.35-54"
            readingIds :=
              [ "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"
              , "R.ER.1COR15.PNEUMATIC_SUBSTANCE_MODEL" ]
            role :=
              "The readings differ on the constitution of the raised body. The formal step requires \
               a bearer-preserving trace."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.ISA.26.19"
            readingIds := ["R.OT.ISA.26.19.BODILY_RISING", "R.OT.ISA.26.19.PEOPLE_RESTORED"]
            role :=
              "The bodily and corporate readings distinguish two possible referents of the promise \
               of rising."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.BABYLONIAN.TALMUD.SANH"
            readingIds := ["R.HISX.BABYLONIAN.TALMUD.SANH.TORAH_AND_RESURRECTION"]
            role := "Provides a classical rabbinic witness linking Torah interpretation to bodily resurrection expectations in b. Sanhedrin 90a."
            kind := .textualWitness } ]
      formalStatement :=
        "A warranted pair has a direct step from the earthly endpoint to the renewed endpoint and \
         the same bearer at both. The day after the last earthly day is strictly before the first \
         renewed day, and no stage has a date strictly between those endpoints."
      boundaryNote :=
        "The passage sets the first renewed day to the last earthly day plus the extra vacant days \
         plus two. Warranted transmission is a premise of the return step."
      flipsUnderReadings := [] }
  , { id := "K.FIN.004"
      domain := .identityAndFinality
      title := "A restored victim and a fresh copy receive different verdicts"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.NewCreationResurrectionAndContinuity.Witness.restored_victim_and_fresh_copy
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.20.1-31"
            readingIds := ["R.GA.JOHN20.WOUNDS_IDENTIFY_THE_RISEN_ONE"]
            role :=
              "The wounds anchor the issue of identifying the sufferer across the return."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.LUKE.24.36-43"
            readingIds := ["R.GA.LUKE24.39.BODILY_CONTINUITY", "R.GA.LUKE24.39.APOLOGETIC_NARRATION"]
            role :=
              "The two readings give different roles to bodily marks in a narrative of \
               recognition."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY", "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role :=
              "The example tests whether a qualitatively matching recipient can receive the \
               particular victim's remedy."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.IGNATIUS.SMYRN"
            readingIds := ["R.HIS.IGNATIUS_SMYRN.PHYSICAL_CONTINUITY",
           "R.HIS.IGNATIUS_SMYRN.APOLOGETIC_MATERIALIZATION"]
            role := "Supplies early second-century anti-docetic testimony to post-resurrection bodily continuity alongside its apologetic-materialization rival reading."
            kind := .textualWitness } ]
      formalStatement :=
        "For every delay, the example contains a resurrected victim and a fresh copy who remembers \
         the victim's past and is incorruptible. The copy shares no earthly bearer and lacks \
         fidelity. Delivering the remedy to the returned victim gives effective redress. Delivering \
         it to the copy fails."
      boundaryNote :=
        "The construction assigns an intact trace to the returned victim and no arriving trace to the \
         copy. Memory and incorruptibility hold for the copy under those assignments. If qualitative \
         duplication counts as personal return, the judgment of whom the remedy reaches must be \
         reevaluated. In the bearer-sensitive model the copy and the recorded victim remain distinct."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }
  , { id := "K.FIN.005"
      domain := .identityAndFinality
      title := "Delivery to the copy fails exactly the victim condition"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Theology.NewCreationResurrectionAndContinuity.Witness.copy_delivery_condition_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role :=
              "The bearer-specific redress requirement identifies the intended recipient."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.ISA.1.16-17"
            readingIds := ["R.OT.ISA.1.16-17.ADVOCACY"]
            role :=
              "The named recipients of justice anchor the question of who actually receives a \
               remedy."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.QUALITATIVE_REPLICA"]
            role :=
              "Supplies the alternative criterion under which qualitative duplication can count as \
               personal return."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role :=
              "Counts total improvement independently of delivery to the recorded victim."
            kind := .formalPremise } ]
      formalStatement :=
        "For the specified remedy delivered to the copy, a redress condition holds exactly when it \
         is different from reaching the victim. Addressing the deprivation, receivability, \
         condemnation of the wrong and restoration of agency all pass."
      boundaryNote :=
        "The verdict, loss and funded remedy are fixed in this example. The delivery address is the \
         fresh copy, and the recorded victim is the returned original. If qualitative duplication \
         counts as personal return, the judgment of whom the remedy reaches must be reevaluated. In \
         the bearer-sensitive model the copy and the recorded victim remain distinct. An aggregate-sum \
         criterion can count an overall gain even when the shipment misses the victim."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA", "R.PREM.ALLOC.AGGREGATE_SUM"] }
  , { id := "K.FIN.006"
      domain := .identityAndFinality
      title := "The same body label can have different accountable bearers"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TimeCausationAndPersistence.DisruptionStage.matching_body_labels_underdetermine_accountability
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.2COR.5.1-10"
            readingIds := ["R.ER.2COR5.EMBODIED_TELOS_BEMA"]
            role :=
              "The pairing of embodiment and accountability motivates asking which person carries \
               the earlier acts."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.EZEK.18.4-20"
            readingIds := ["R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY"]
            role :=
              "Liability belongs to the actor, so assigning the earlier bearer matters even when \
               the endpoint labels match."
            kind := .textualWitness } ]
      formalStatement :=
        "Under identity reconstitution the earlier and later false labels have the same bearer. \
         Under exchanged reconstitution the earlier false label has a different bearer from the \
         later false label and the same bearer as the later true label."
      boundaryNote :=
        "The example uses two Boolean body labels and zero vacant ticks on both routes. Only the \
         map that resumes the bearers changes. Accountability for every bearer-indexed predicate \
         follows bearer identity."
      flipsUnderReadings := [] }
  , { id := "K.FIN.007"
      domain := .identityAndFinality
      title := "One shipment must cover the combined requirements of two distinct losses"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.JusticeRedressAndFinality.two_losses_require_combined_quantity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role :=
              "Effective redress requires sufficient credit for the particular loss on a claim held by \
               its victim."
            kind := .formalPremise } ]
      formalStatement :=
        "Fix a verdict and two distinct losses. If the same shipment provides effective redress for \
         both under that verdict, the sum of their required quantities is at most the shipment's \
         quantity."
      boundaryNote :=
        "Two distinct losses can belong to the same victim. Each loss requires its own credited claim, \
         and their combined credit is bounded by the shipment's quantity. Sufficient stock alone does \
         not establish the other conditions of effective redress."
      flipsUnderReadings := [] }
  , { id := "K.FIN.008"
      domain := .identityAndFinality
      title := "Gifted belonging and finite participation with room to grow"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.JusticeRedressAndFinality.gift_loss_vocation_and_growth_coexist
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.1COR.3.11-15"
            readingIds :=
              [ "R.ER.1COR3.MINISTERIAL_REWARD_LOSS"
              , "R.ER.1COR3.PURGATIVE_FIRE_PARADIGM"
              , "R.PHIL.FS008.R1" ]
            role :=
              "The readings distinguish loss of work or reward from a purgative account of \
               judgment."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.REV.22.1-5"
            readingIds :=
              [ "R.ER.REV22.HEALED_NATIONS_NO_CURSE"
              , "R.ER.REV22.CONTINUOUS_HEALING_OPENNESS" ]
            role :=
              "The two readings supply different accounts of ongoing healing in a fulfilled \
               community."
            kind := .textualWitness } ]
      formalStatement :=
        "There is a two-person community in which everyone belongs by gift. One person misses \
         entrusted care at time zero and performs it at time one. The two have different vocations \
         at the observed scores. Each person's participation increases strictly at every step, \
         stays in [1, 2) and tends to 2."
      boundaryNote :=
        "This is one constructed service history. Changing the missed care alone raises the \
         person's recognized score and changes the assigned vocation. The participation sequence is \
         2 - 1/(n + 1)."
      flipsUnderReadings := ["R.PHIL.FS008.R1"] }
  , { id := "K.FIN.009"
      domain := .identityAndFinality
      title := "Irreversible refusal is compatible with two different ends"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.JusticeRedressAndFinality.irreversible_refusal_allows_distinct_destinies
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.MATT.25.41-46"
            readingIds :=
              [ "R.GA.MATT25.46.ECT"
              , "R.GA.MATT25.46.CONDITIONAL_CESSATION"
              , "R.GA.MATT25.46.RESTORATIVE_PRUNING"
              , "R.PHIL.FS003.R1" ]
            role :=
              "The three readings give distinct accounts of punishment in the coming age."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.AUGUSTINE.DECD.21"
            readingIds := ["R.HIS.AUGUSTINE.SYMMETRIC_ENDLESS_PENALTY"]
            role :=
              "Augustine's duration argument anchors the continuing-punishment reading."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.ARNOBIUS.ADVNAT"
            readingIds := ["R.HIS.ARNOBIUS.CONDITIONAL_CESSATION"]
            role :=
              "Arnobius supplies a historical reading of final death as cessation."
            kind := .textualWitness }
        , { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role :=
              "Universal eventual free assent excludes a life with permanent refusal."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.4EZRA"
            readingIds := ["R.HISX.4EZRA.JUDICIAL_FINALITY"]
            role := "Supplies a Second-Temple Jewish apocalypse framing a decisive judicial boundary after which forbearance ends (4 Ezra 7:33)."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.1ENOCH"
            readingIds := ["R.HISX.1ENOCH.INTERMEDIATE_JUDGMENT"]
            role := "Attests a Second-Temple distinction between intermediate postmortem custody and the final great judgment (1 Enoch 22:4)."
            kind := .textualWitness } ]
      formalStatement :=
        "There are two histories agreeing through time zero, both with irreversible refusal at \
         zero. One has lasting conscious exclusion and the other has terminal cessation."
      boundaryNote :=
        "Irreversibility here requires an actual free decline and rules out later free acceptance in \
         every continuation agreeing through that date. It leaves continued existence open. Requiring \
         eventual free assent for every life excludes both permanent-refusal witnesses."
      flipsUnderReadings := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY", "R.PHIL.FS003.R1"] }
  , { id := "K.FIN.010"
      domain := .identityAndFinality
      title := "Finite liability and irrevocable refusal force cessation under proportionality"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.JusticeRedressAndFinality.finite_liability_refusal_forces_cessation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.MATT.10.28"
            readingIds :=
              [ "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"
              , "R.GA.MATT10.28.RUIN_WITHOUT_EXTINCTION"
              , "R.GA.MATT10.28.WARNING_CAPABILITY"
              , "R.PHIL.FS004.R1" ]
            role :=
              "The verb ἀπολέσαι supplies competing readings of destruction, continuing ruin and a \
               warning about what God can do."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.ARNOBIUS.ADVNAT"
            readingIds := ["R.HIS.ARNOBIUS.CONDITIONAL_CESSATION"]
            role :=
              "His account supplies a patristic instance of the cessation outcome."
            kind := .textualWitness }
        , { sourceId := "SRC.PREMX.RIVAL.AUGUSTINIAN_REFORMED_ECT"
            readingIds := ["R.PREMX.RIVAL.ECT_INFINITE_DIGNITY_GRAVITY"]
            role :=
              "The infinite-gravity reading changes the liability premise used to exclude endless \
               sanction."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.WISDOM.SOL"
            readingIds := ["R.HISX.WISDOM.SOL.RIGHTEOUS_HOPE"]
            role := "Scopes immortality specifically to the hope of the righteous (Wis 3:1-4), providing a Second-Temple comparison against assuming intrinsic indestructibility of every soul."
            kind := .textualWitness } ]
      formalStatement :=
        "In a moral history with strict finite proportionality, no infinite gravity and bounded \
         renewed debt, irrevocable free refusal entails terminal cessation."
      boundaryNote :=
        "Refusal requires an excluded person who freely declines and never later freely accepts. With \
         finite gravity, proportionality requires initial debt plus renewed debt through t + 1 to \
         cover t + 1 at every excluded time t. Unbounded renewed debt also removes the \
         finite-liability premise. Irrevocability here constrains the realized future."
      flipsUnderReadings := ["R.PREMX.RIVAL.ECT_INFINITE_DIGNITY_GRAVITY", "R.PHIL.FS004.R1"] }
  , { id := "K.FIN.011"
      domain := .identityAndFinality
      title := "Everyone can be restored without a common deadline"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.JusticeRedressAndFinality.universal_restoration_without_common_deadline
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.ROM.5.18-19"
            readingIds :=
              [ "R.ER.ROM5.UNIVERSAL_SYMMETRY"
              , "R.ER.ROM5.FEDERAL_ASYMMETRY"
              , "R.ER.ROM5.PROVISIONAL_OFFER" ]
            role :=
              "The parallel uses εἰς πάντας ἀνθρώπους on both sides. The readings differ on its \
               population scope. A universal quantifier alone gives no common date."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.GREGORYNYSSA.DEANIMA"
            readingIds := ["R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION"]
            role :=
              "Gregory's restorative horizon supplies a patristic comparison for the universally \
               restored population."
            kind := .textualWitness }
        , { sourceId := "SRC.PREMX.RIVAL.CONDITIONAL_IMMORTALITY"
            readingIds := ["R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION"]
            role :=
              "A sentence ending in actual permanent loss excludes the witness in which every person \
               eventually enters communion."
            kind := .formalPremise } ]
      formalStatement :=
        "There is a population indexed by the natural numbers in which every person freely accepts \
         an invitation while excluded and later enters communion, yet at no time is the whole \
         population in communion."
      boundaryNote :=
        "Person n accepts at time n and enters communion at time n + 1. Individual restoration times \
         in this infinite population have no uniform bound. An actual permanently lost person would \
         exclude this universally restored population."
      flipsUnderReadings := ["R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION"] }
  , { id := "K.FIN.012"
      domain := .identityAndFinality
      title := "Redress and the exact conditions for cessation or restoration"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality.CompleteRedemptiveArchitectureTheorem
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.NT.REV.20.10-15"
            readingIds :=
              [ "R.ER.REV20.ECT_SHARED_FATE"
              , "R.ER.REV20.SECOND_DEATH_EXTINCTION"
              , "R.ER.REV20.REFINING_CRUCIBLE" ]
            role :=
              "Readings of the lake of fire and ὁ θάνατος ὁ δεύτερος distinguish shared torment, \
               second death and refinement. Endless punishment requires changing settlement or \
               release."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.MATT.25.41-46"
            readingIds :=
              [ "R.GA.MATT25.46.RESTORATIVE_PRUNING"
              , "R.GA.MATT25.46.CONDITIONAL_CESSATION"
              , "R.GA.MATT25.46.ECT"
              , "R.PHIL.FS001.R2"
              , "R.PHIL.FS003.R2" ]
            role :=
              "The force of κόλασιν αἰώνιον anchors the competing judgments of restoration, \
               cessation and continuing punishment."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.ROM.5.18-19"
            readingIds :=
              [ "R.ER.ROM5.UNIVERSAL_SYMMETRY"
              , "R.ER.ROM5.FEDERAL_ASYMMETRY"
              , "R.ER.ROM5.PROVISIONAL_OFFER" ]
            role :=
              "The readings distinguish universal restoration from a restricted or conditional \
               scope."
            kind := .textualWitness }
        , { sourceId := "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
            readingIds := ["R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"]
            role :=
              "Supplying eventual free assent for every life selects the restoration branch."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role :=
              "Admits a life that keeps deliberating when eventual settlement is withdrawn."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
            readingIds := ["R.PREM.H4.UNRESTRICTED_SEAL"]
            role :=
              "An unrestricted seal can take effect without the voluntariness required in these shared \
               worlds."
            kind := .formalPremise } ]
      formalStatement :=
        "From time five the example has safety, pardon, healing, repentance and renewal, with \
         burden tending to zero. Its early review records uncompensated horror. Under the shared \
         life laws some cessation occurs exactly when some life records an irrevocable voluntary \
         seal, and all are restored exactly when all eventually assent freely. Finite rosters \
         realize both branches. No shared world contains a ledger with punishment at every date."
      boundaryNote :=
        "Eventual settlement and release rule out perpetual punishment in these shared worlds. Endless \
         deliberation requires dropping eventual settlement. The perpetual-punishment models use \
         different settlement or release laws. Allowing a seal to take effect without voluntary \
         assessment withdraws the voluntariness premise."
      flipsUnderReadings :=
        [ "R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"
        , "R.PREM.H4.OSCILLATION"
        , "R.PREM.H4.UNRESTRICTED_SEAL"
        , "R.ER.REV20.ECT_SHARED_FATE"
        , "R.GA.MATT25.46.ECT"
        , "R.PHIL.FS001.R2"
        , "R.PHIL.FS003.R2" ] } ]

theorem historyChristologyFinalityConclusions_ids_nodup :
    DDF.Sources.listNoDups (historyChristologyFinalityConclusions.map ConclusionEntry.id) = true := by decide

theorem historyChristologyFinalityConclusions_count :
    45 ≤ historyChristologyFinalityConclusions.length := by decide

end DDF.Kernel
