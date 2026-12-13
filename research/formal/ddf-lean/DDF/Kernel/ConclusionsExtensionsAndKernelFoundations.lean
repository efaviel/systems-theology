import DDF.Kernel.ConclusionSchema
import DDF.Extensions
import DDF.MindAndLanguage
import DDF.DeepReality.PlanetaryBoundariesAndSustainability
import DDF.DeepReality.MontagueCompositionalLinguistics
import DDF.Rivals
import DDF.Kernel.PhilologyLattice
import DDF.Kernel.MeaningExtractionEngine
import DDF.Kernel.TreebankMorphologyBridge
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Kernel.TemporalCovenantAndDivergence
import DDF.Kernel.BlindDiscoveryMathBridges
import DDF.Kernel.BlindDiscoveryPremises
import DDF.Kernel.EpistemicFoundations
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import DDF.Kernel.ExpandedTextualCorpusSynthesis
import DDF.Kernel.LogicEngine
import DDF.Kernel.HingeClosureFoundations
import DDF.Kernel.LogosOneRealityBridge
import DDF.Kernel.EmpiricalCalibrationFoundations
import DDF.Kernel.AppliedCalibrationFoundations
import DDF.Kernel.MultiStreamTestimonyAndInformationBridges
import DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems
import DDF.Kernel.MultiStudyMetaCalibration

/-!
# Extensions and kernel foundations

The source bindings identify premises, measurements and textual readings used
to apply each theorem. A reading listed under `flipsUnderReadings` changes a
premise, excludes a witness, or changes the criterion for applying the result.
-/

namespace DDF.Kernel

def extensionsAndKernelFoundationsConclusions : List ConclusionEntry :=
  /- Mind, language and AI -/
  [ { id := "K.MND.014"
      domain := .mindLanguageAndAI
      title := "The same adaptive probe answers permit inverted or absent experience"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality.inverted_valence_and_zombie_equivalence
      dependsOn := ["K.MND.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
            readingIds :=
              ["R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION",
               "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"]
            role :=
              "A sufficiency rule for functional probes would exclude the subjects with divergent experience."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role :=
              "Covert command following in some behaviorally unresponsive patients illustrates the limits of a motor readout."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.SCHNELL.EFSA.WELFARE"
            readingIds := ["R.EMPX.SCHNELL.PRECAUTIONARY_SENTIENCE_GRADING"]
            role :=
              "The sentience assessments weigh several behavioral and physiological indicators when inferring affect in other species."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Three subjects return identical answers to every adaptive probe. Two have opposite valence at every nonneutral episode and retain standing. The third has no phenomenal episodes and lacks standing under the same criterion."
      boundaryNote :=
        "The monitor exposes the entire counter state. The construction varies the assignment of experience to that state and grounds standing in the presence of experience."
      flipsUnderReadings := ["R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"] }

  , { id := "K.MND.015"
      domain := .mindLanguageAndAI
      title := "An accurate observation can be overwhelmed by a false public report"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception.truthful_perception_captured
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.CONFORMITY.ASCH"
            readingIds := []
            role :=
              "Asch's line judgments supply an observed setting where a unanimous public answer conflicts with visible evidence."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "The studies distinguish circulation from belief, two quantities that would need separate measurements in an application."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.EXOD.23.1-9"
            readingIds := ["R.OTTH.EXOD.23.1-9.EVIDENCE"]
            role :=
              "The Hebrew court instruction addresses both false reports and pressure to follow a crowd."
            kind := .thematicParallel } ]
      formalStatement :=
        "The actual value and the direct observation are both zero. With direct precision 1/(n+1) and message precision n+1, the posterior mass outside any positive radius around the false report of one tends to zero."
      boundaryNote :=
        "The report and observation stay fixed. The concentration comes from the assigned precisions, so using the example for an audience requires evidence about the weights it actually gives each channel."
      flipsUnderReadings := [] }

  , { id := "K.MND.016"
      domain := .mindLanguageAndAI
      title := "Every continuous crossing between the two habits reaches the same barrier height"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.sharp_crossing_barrier
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SCHURGER.MAOZ.VOLITION"
            readingIds := ["R.EMPX.VOLITION.DELIBERATE_CHOICE_PRESERVED"]
            role :=
              "The contrast between arbitrary movements and deliberate choices limits how readiness signals can be used to estimate a barrier to action."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.LALLY.GOLLWITZER.HABITS"
            readingIds := ["R.EMPX.LALLY.HABIT_GRACE_OVER_STREAKS"]
            role :=
              "Repeated practice and changing automaticity give an empirical interpretation to the bias parameter."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.PAUL.PHIL.4.4-9"
            readingIds := ["R.PAUL.PHIL.4.4-9.PRACTICED_ATTENTION"]
            role :=
              "The Greek imperatives connect sustained attention with putting learned conduct into practice."
            kind := .thematicParallel } ]
      formalStatement :=
        "For a bias b between minus one and one inclusive, every continuous path from minus one to one reaches a point where the potential has changed by (1-b)² from its value at minus one. The potential attains its maximum on this interval at minus b."
      boundaryNote :=
        "The endpoints represent the destructive and virtuous habits. The height follows from the specified two-well potential. Estimating a person's bias from observed behavior requires a measurement model."
      flipsUnderReadings := [] }

  , { id := "K.MND.017"
      domain := .mindLanguageAndAI
      title := "One word and a binary composition rule yield infinitely many denotations"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality.infinite_productivity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
            readingIds := ["R.PREMX.MIND.WORLD_GROUNDED_INTENTIONALITY"]
            role :=
              "The premise distinguishes a compositional value from the further relation that gives an expression a referent in the world."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.FEDORENKO.LANGUAGE.2024"
            readingIds := ["R.EMPX.FEDORENKO.THOUGHT_BEYOND_TEXT"]
            role :=
              "The language and number dissociations limit the cognitive reading of this construction, whose denotations are numbers."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any chosen word, natural numbers embed into expression trees so that distinct indices have distinct meanings under the counting interpretation. Its range of meanings is infinite."
      boundaryNote :=
        "Each leaf contributes one and each join adds its children's values. The witness uses a single word repeatedly. The choice of interpretation supplies the distinction between the results."
      flipsUnderReadings := [] }

  , { id := "K.MND.018"
      domain := .mindLanguageAndAI
      title := "Declining recall preserves a standing assessment grounded in the bearer"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity.memory_loss_preserves_standing
      dependsOn := ["K.ONT.011"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.EMBODIED_ORGANISMIC_CONTINUITY"
            readingIds := ["R.PREMX.BIO.EMBODIED_NONDUPLICATE_CONTINUITY"]
            role :=
              "The organismic reading locates persistence in the continuing bearer across cognitive change."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.MEMORY.LOFTUS"
            readingIds := []
            role :=
              "Changes in remembered content under suggestion illustrate why an assessment based on recall can vary within one person's history."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.PAUL.1COR.12.12-27"
            readingIds := ["R.PAUL.1COR.12.12-27.INDISPENSABLE_MEMBERS"]
            role :=
              "Paul's description of seemingly weaker members as indispensable supplies an example of standing amid unequal capacities."
            kind := .thematicParallel } ]
      formalStatement :=
        "On an embodied course, stepwise loss or constancy of recall makes recall nonincreasing over all dates. If stages of the same bearer receive the same standing assessment, every stage has the initial bearer and the initial assessment."
      boundaryNote :=
        "The course supplies continuity and the assessment respects it. The recall hypothesis orders the memory scores independently of those two facts."
      flipsUnderReadings := [] }

  , { id := "K.MND.019"
      domain := .mindLanguageAndAI
      title := "A threatened exit prevents a covenant from adding obligations"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant.Occasion.coerced_covenant_inert
      dependsOn := ["K.CHR.011"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
            readingIds := ["R.PREMX.MIND.GOOD_FAITH_COVENANT_DISCLOSURE"]
            role :=
              "The commitment premise treats the terms of the exchange as conditions on the force of the utterance."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.PAUL.PHLM.8-21"
            readingIds :=
              [ "R.PAUL.PHLM.8-21.MANUMISSIVE_APPEAL"
              , "R.PAUL.PHLM.8-21.KINSHIP_WITHIN_STATUS"
              , "R.PHIL.HTQ003.R2" ]
            role :=
              "Paul contrasts compulsion and voluntary goodness in his appeal. The competing readings concern the social outcome of that appeal."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.RUTH.1.16-17"
            readingIds := ["R.OTTH.RUTH.1.16-17.KINSHIP"]
            role :=
              "Ruth's pledge follows Naomi's invitation to return, a textual example in which permission to leave matters to the commitment."
            kind := .textualWitness } ]
      formalStatement :=
        "If either the speaker or the hearer faces reprisal for an exit offered under the covenant, updating the obligation ledger with that covenant returns the original ledger."
      boundaryNote :=
        "The threat and the offered exit must concern the same party and the same option. Existing obligations persist through the attempted exchange."
      flipsUnderReadings := ["R.PHIL.HTQ003.R2"] }

  , { id := "K.MND.020"
      domain := .mindLanguageAndAI
      title := "Pooling a tree preserves total precision and the sum of precision-weighted observations"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.MindAndLanguage.PredictiveMindAndAttention.Hierarchy.sufficient_statistics
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.BARSALOU.WALSH.EMBODIED"
            readingIds := []
            role :=
              "The predictive-processing review examines the empirical interpretation of hierarchically weighted sensory evidence."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NOETEL.LABORDE.CLINICAL"
            readingIds := ["R.EMPX.NOETEL.LOW_BIAS_EVIDENCE_DISCIPLINE"]
            role :=
              "The exercise and breathing studies illustrate why a pooled clinical estimate still needs an assessment of bias in its inputs."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In any finite hierarchy of estimates, posterior precision equals the sum of leaf precisions. Its precision times its mean equals the sum of each leaf's precision times its mean."
      boundaryNote :=
        "The identities use the model's precision-weighted pooling rule at every branch. Correlation and systematic bias require separate treatment when the leaves represent observations."
      flipsUnderReadings := [] }

  , { id := "K.MND.021"
      domain := .mindLanguageAndAI
      title := "A positive cue accompanies both truth values exactly at interior error rates"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.AestheticsTruthAndManipulation.positive_cue_straddles_truth_iff
      dependsOn := ["K.MAT.006"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
            readingIds := ["R.EMPX.IBRAHIM.WARMTH_TRUTHFULNESS_TRADEOFF"]
            role :=
              "The reported tradeoff between conversational warmth and accuracy gives a concrete setting where an appealing cue can accompany error."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.1SAM.16.7"
            readingIds := ["R.OTTH.1SAM.16.7.DISCERNMENT"]
            role :=
              "The warning about judging by outward appearance supplies a textual instance of a visible cue with limited evidential reach."
            kind := .thematicParallel } ]
      formalStatement :=
        "With a fair binary state and a symmetric cue channel, a positive cue has positive joint mass with both a true and a false assertion exactly when the error probability lies strictly between zero and one."
      boundaryNote :=
        "At zero error the cue identifies the state. At unit error it identifies the opposite state. The equivalence concerns possible positive-mass cases, even for very rare errors."
      flipsUnderReadings := [] }

  , { id := "K.MND.022"
      domain := .mindLanguageAndAI
      title := "Every finite proxy audit permits opposite welfare trends beyond its range"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Extensions.AIAlignmentAndGoodhartTaxonomy.finite_audit_opposite_continuations
      dependsOn := ["K.MND.005"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.GOODHART.1975"
            readingIds := ["R.EMP.GOODHART.PROXY_COLLAPSE"]
            role :=
              "The proxy reading distinguishes performance on an observed target from success on the underlying objective."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
            readingIds := ["R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"]
            role :=
              "Shortcut examples supply cases where benchmark agreement masks a change in behavior off the tested distribution."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BRYNJOLFSSON.GMYREK.AILABOR"
            readingIds := ["R.EMPX.AI_LABOR.TASK_HETEROGENEITY"]
            role :=
              "Task-dependent productivity effects identify a concrete limitation of extending a measured performance gain to a wider set of tasks."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every finite audit of natural-number actions there are two objectives with proxy score n at every action n. Both have welfare n through a positive cutoff covering the audit. At cutoff plus k, one still has welfare cutoff plus k while the other has welfare cutoff minus k."
      boundaryNote :=
        "The cutoff depends on the audit. Both objectives agree even on intervening unaudited actions below it, so extrapolation needs a constraint on how welfare continues."
      flipsUnderReadings := [] }

  , { id := "K.MND.023"
      domain := .mindLanguageAndAI
      title := "Filtering which reports appear can reverse an odds update"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Extensions.EpistemicEchoChambersAndPropaganda.selective_publication_can_reverse
      dependsOn := ["K.MND.015"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "Resharing studies distinguish selection into a visible stream from the underlying distribution of judgments."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.OSC.REPRODUCIBILITY.2015"
            readingIds := []
            role :=
              "Replication outcomes supply a reason to examine the evidential weight assigned to a published positive result. The numerical filters here are constructed."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role :=
              "The update uses the affirmative probabilities conditional on having entered each published sample."
            kind := .formalPremise } ]
      formalStatement :=
        "Starting from even odds, a positive report with raw probabilities 3/4 and 1/4 yields odds of 3. Conditioning on publication under the two specified filters gives odds of 12/19 for that same affirmative answer."
      boundaryNote :=
        "Under the first hypothesis the filter publishes positive answers with probability 1/32 and negative answers with probability 1/2. Under the second it publishes either with probability 1/2."
      flipsUnderReadings := [] }

  , { id := "K.MND.024"
      domain := .mindLanguageAndAI
      title := "The same enrollment record and score can span the full assistance allowance"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Extensions.PedagogyAndAuthenticMastery.enrollment_score_collision
      dependsOn := ["K.PER.002"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
            readingIds :=
              ["R.PREMX.MIND.SCAFFOLDED_HABIT_FORMATION",
               "R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"]
            role :=
              "Treating the observed score as a sufficient measure of formation identifies performances that differ under an unaided assessment."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.PAUL.EPH.4.1-14"
            readingIds := ["R.PAUL.EPH.4.1-14.EQUIPPED_COMMUNITY"]
            role :=
              "The equipping reading distinguishes help supplied by teachers from the maturity to which learners grow."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.SYN.MATT.7.15-23"
            readingIds := ["R.SYN.MATT.7.15-23.FRUIT"]
            role :=
              "The contrast between profession and fruit supplies a textual parallel for checking what an outward marker establishes."
            kind := .thematicParallel } ]
      formalStatement :=
        "For any aid cap c in the unit interval and either enrollment status, two submissions share the transcript recording that status and score c. One has independent mastery zero and the other has independent mastery c."
      boundaryNote :=
        "Assistance supplies a fraction of the work left unfinished. A novice using aid c and a learner at level c working unaided produce the same score. The gap is positive whenever c is positive."
      flipsUnderReadings := ["R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"] }

  , { id := "K.MND.025"
      domain := .mindLanguageAndAI
      title := "Reversing quantifier scope changes the truth of the same sentence"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.DeepReality.MontagueCompositionalLinguistics.ScopeExample.quantifier_scope_ambiguity
      dependsOn := ["K.MND.017"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.1TIM.2.3-6"
            readingIds :=
              [ "R.ER.1TIM2.UNIVERSAL_SALVIFIC_WILL"
              , "R.ER.1TIM2.ALL_CLASSES_RESTRICTION"
              , "R.PHIL.SC010.R1" ]
            role :=
              "The rival readings of 'all people' illustrate the need to specify a quantifier's range when assigning truth conditions to a text."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := ["R.ER.1COR15.UNIVERSAL_VIVIFICATION", "R.ER.1COR15.TAGMA_RESTRICTED"]
            role :=
              "The use of 'all' alongside an ordering of groups gives a second Greek example where the domain of quantification matters."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a two-person model where each person loves just themself, the sentence 'every person loves some person' is true with the universal quantifier outermost and false with the existential quantifier outermost. The two derivations have identical words."
      boundaryNote :=
        "A different beloved may witness the existential for each lover in the first reading. The other reading requires one beloved shared by both."
      flipsUnderReadings := ["R.PHIL.SC010.R1"] }

  /- Biology and origins -/
  , { id := "K.BIO.013"
      domain := .biologyAndOrigins
      title := "Crossing a tipping threshold persists when regeneration there ceases"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.PlanetaryBoundariesAndSustainability.BoundarySystem.irreversible_tipping_trap
      dependsOn := ["K.BIO.010"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
            readingIds := ["R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR"]
            role :=
              "Earth-system assessments motivate separate pressures and boundary-specific thresholds. The irreversible loss of regeneration is an assumption of the model."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.EXTINCTIONS.SEPKOSKI"
            readingIds := []
            role :=
              "The marine fossil record documents persistent losses following large extinction events, a historical setting for examining recovery assumptions."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "If pressure on one ecological boundary strictly exceeds its tipping threshold at date m, pressure on that boundary exceeds the same threshold at every later date under the policy."
      boundaryNote :=
        "The model sets regeneration of that component to zero above its tipping threshold, and extraction can only add pressure. Crossing the lower safety ceiling alone does not meet the tipping hypothesis."
      flipsUnderReadings := [] }

  , { id := "K.BIO.014"
      domain := .biologyAndOrigins
      title := "A single harvest that leaves too little in reserve causes the stock trajectory to fail"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.IntergenerationalObligationsAndEcology.collapse_iff_prefix_deficit
      dependsOn := ["K.BIO.013"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
            readingIds :=
              ["R.PREMX.BIO.INTERGENERATIONAL_STEWARDSHIP_CAP",
               "R.PREMX.BIO.POSITIVE_DISCOUNT_EXTRACTION"]
            role :=
              "The floor reading requires a stock to be preserved for successors. A discounted extraction objective can accept a breach."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.FAO.WORLDBANK.POVERTY.2024"
            readingIds := []
            role :=
              "Food-security assessments give an application where the timing of a shortfall matters even if later supply recovers."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.DEUT.24.14-22"
            readingIds := ["R.OTTH.DEUT.24.14-22.PROVISION"]
            role :=
              "Same-day wages and the instruction to leave part of the harvest specify whose provision must be available and when."
            kind := .thematicParallel } ]
      formalStatement :=
        "The stock trajectory has failed by date n exactly when some date k before n has cumulative balance minus the harvest at k strictly below the reserve. The balance at k includes only earlier harvests and growth."
      boundaryNote :=
        "The reserve is tested before each period's growth is added. Equality preserves the trajectory, and a later surplus cannot undo an earlier failed test."
      flipsUnderReadings := ["R.PREMX.BIO.POSITIVE_DISCOUNT_EXTRACTION"] }

  , { id := "K.BIO.015"
      domain := .biologyAndOrigins
      title := "Repeated selection can approach full reliability exactly when faithful types survive better"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.EvolutionaryReliabilityAndEAAN.Channel.arbitrarily_reliable_iff
      dependsOn := ["K.BIO.004"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
            readingIds := ["R.EMPX.KOLCHINSKY.SEMANTIC_VIABILITY_SPLIT"]
            role :=
              "The viability analysis distinguishes information that helps a system persist from accuracy on a specified task."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BLOUNT.LENSKI.2012"
            readingIds := ["R.EMPX.BLOUNT.CONTINGENT_NOVELTY_PATHWAYS"]
            role :=
              "The historical dependence of citrate use in experimental evolution illustrates a limit on treating a retention advantage as fixed across genetic backgrounds."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Suppose both faithful and inverting types have positive initial frequency. For every target frequency below one, some supported round of stationary selection takes the faithful frequency above the target exactly when its per-round retention exceeds the inverter's."
      boundaryNote :=
        "Types persist along lineages and the same channel is reapplied. Both types may survive a round. Their relative retention determines the result."
      flipsUnderReadings := [] }

  , { id := "K.BIO.016"
      domain := .biologyAndOrigins
      title := "A truth-directed filter improves survivor reliability only under an exact support condition"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.EvolutionaryReliabilityAndEAAN.Ecology.teleological_premium_iff
      dependsOn := ["K.BIO.015"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
            readingIds :=
              ["R.PREMX.BIO.TELEONOMY_EVOLVED_CHECKPOINTS",
               "R.PREMX.BIO.DESIGN_INFERENCE_COORDINATED_ORIGIN"]
            role :=
              "The two readings motivate comparing ordinary viability selection with an additional directed mechanism. Each mechanism still needs retention rates."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.COGNITIVE_DEBUNKING"
            readingIds := ["R.PREM.RIVAL.DEBUNKING_ORIGIN_UNDERCUT"]
            role :=
              "The origin-based challenge to belief reliability makes the proportion of faithful faculties among survivors the quantity at issue."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.PLATO.TIMAEUS"
            readingIds := ["R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT"]
            role :=
              "The maker's purposive ordering supplies a historical example of an aim. A numerical advantage for truth requires its own premise."
            kind := .thematicParallel } ]
      formalStatement :=
        "Given positive survivor mass in both models, adding a filter to the same ecology raises the faithful share exactly when the initial share is strictly between zero and one, both types can pass the ecological filter, and the added filter retains faithful types at a higher rate."
      boundaryNote :=
        "The comparison holds the ecology and action decoder fixed. If selection has already removed a type, changing the relative retention of the two types cannot strictly improve the survivor composition."
      flipsUnderReadings := [] }

  /- Physics and cosmology -/
  , { id := "K.PHY.027"
      domain := .physicsAndCosmology
      title := "Uncertainty about the prior gives an exact interval for the mass of a habitable window"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.FineTuningAndMeasureProblems.attainable_window_mass_iff
      dependsOn := ["K.PHY.002"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
            readingIds :=
              ["R.PREMX.PHYS.UNIFORM_PARAMETER_MEASURE",
               "R.PREMX.PHYS.OBSERVER_WEIGHTED_SELECTION_MEASURE"]
            role :=
              "The readings specify different starting measures on the same parameter window."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
            readingIds :=
              ["R.EMPX.ADAMS.CONSTRAINED_HABITABILITY_WINDOW",
               "R.EMPX.ADAMS.MULTIPARAMETER_COMPENSATION"]
            role :=
              "The astrophysical studies describe regions compatible with stars and chemistry, including compensation across parameters. These regions define candidate events to measure."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let a measurable window have points both inside and outside, baseline probability m, and mixture weight ε in [0,1]. Replacing that fraction of the baseline prior by an arbitrary probability law gives exactly the interval [(1-ε)m, (1-ε)m+ε] of window probabilities."
      boundaryNote :=
        "Point masses inside and outside the window attain the endpoints. The width is ε even when the baseline already puts mass zero or one on the window."
      flipsUnderReadings := [] }

  /- Personhood and redress -/
  , { id := "K.PER.029"
      domain := .personhoodAndRedress
      title := "A secure base requires both a tolerable cue load and enough capacity for the task"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.AttachmentAndTraumaDynamics.secureBase_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.ATTACHMENT.BOWLBY"
            readingIds := []
            role :=
              "Secure-base observation gives behavioral content to settling and exploration in the presence of a caregiver."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
            readingIds := ["R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT"]
            role :=
              "The child-attachment evidence links exposure to interparental conflict with security, motivating separate injury and security inputs."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.CDC.YRBS.PARENTS.2023"
            readingIds := []
            role :=
              "Youth surveillance and parental stress reports describe burdens and protective relationships at population scale. They supply no individual bandwidth cutoff."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
            readingIds := ["R.EMPX.NGUYENFENG.TIC_EVIDENCE_HUMILITY"]
            role :=
              "The trauma-informed care review limits the clinical interpretation of the two modeled thresholds."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a positive task size, the secure-base condition holds exactly when the cue ceiling plus trauma load fits within attachment security plus the release threshold, and trauma load plus task size fits within regulatory bandwidth."
      boundaryNote :=
        "The first inequality guarantees settling for every allowed cue from either prior alarm state. The second tests whether the task fits. A finding about one margin leaves the other to be assessed."
      flipsUnderReadings := [] }

  , { id := "K.PER.030"
      domain := .personhoodAndRedress
      title := "Affordable childcare covers a time shock only up to the net time it frees"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.CaregiverEconomicsAndTimePoverty.access_iff_time_frontier
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.GILESCORTI.URBAN.HEALTH.2016"
            readingIds := []
            role :=
              "The accessibility studies identify travel time as a cost of reaching a service, the role pickup plays in the inequality."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.DEUT.5.12-15"
            readingIds := ["R.OTTH.DEUT.5.12-15.REST"]
            role :=
              "The Sabbath instruction extends rest to household workers, giving a textual instance of a rest floor in a household time budget."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.INEQUALITY.RAWLS.CAPABILITY"
            readingIds := []
            role :=
              "The capability comparison motivates evaluating whether a service is usable given a household's constraints."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "A feasible day exists exactly when ordinary load plus the shock fits within the day plus net childcare relief. Relief is the smaller of care needed and care affordable, less pickup time, with a floor of zero."
      boundaryNote :=
        "The household may decline the offer. Pickup that consumes all the purchased time leaves the original time budget in force. Ordinary load includes paid work, commuting, care and protected rest."
      flipsUnderReadings := [] }

  , { id := "K.PER.031"
      domain := .personhoodAndRedress
      title := "One proportional sanction rate exists exactly when the sanctions pass two tests"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.ProportionalJusticeAndRestorativeGame.commonTariff_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.EXOD.21.22-25"
            readingIds := ["R.OTTH.EXOD.21.22-25.MOTHER", "R.OTTH.EXOD.21.22-25.EITHER", "R.PHIL.HTQ007.R1"]
            role :=
              "Both readings connect sanction to the injury assessed. They differ over whose injury enters the assessment."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.LUKE.12.47-48"
            readingIds := ["R.GA.LUKE12.48.GRADED_ACCOUNTABILITY"]
            role :=
              "The different responses to knowing and unknowing conduct motivate grading liability before a rate is applied."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.GEN.9.5-6"
            readingIds := ["R.OTTH.GEN.9.5-6.IMAGE"]
            role :=
              "The accounting for shed blood identifies a specific wrong and bearer to whom an assessment attaches."
            kind := .thematicParallel } ]
      formalStatement :=
        "A single rate between zero and one scales every liability to its sanction exactly when each sanction lies between zero and its own liability and, for every pair, each sanction times the other liability gives the same product."
      boundaryNote :=
        "Zero liability requires a zero sanction. The pairwise test uses multiplication, so it also applies when some or all liabilities vanish."
      flipsUnderReadings := ["R.PHIL.HTQ007.R1"] }

  /- Institutions and safeguarding -/
  , { id := "K.INS.036"
      domain := .institutionsAndSafeguarding
      title := "A timely appeal exists exactly when both filing and review can finish in time"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.AlgorithmicRecourseAndDueProcess.AppealWindow.exists_timely_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
            readingIds :=
              ["R.PREMX.GOV.STRICT_LT_DUE_CUTOFF",
               "R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY"]
            role :=
              "A strict end date changes the equality case. The distinction matters when comparing a posted appeal decision with the expiry of a restriction."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.DSA.OECD.WILLIAMS.LAW"
            readingIds := ["R.EMPX.WILLIAMS.IRREVERSIBLE_ERROR_CONSTRAINT"]
            role :=
              "The recourse materials distinguish an opportunity to challenge a decision from review that arrives in time to prevent irreversible harm."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.SYN.LUKE.18.1-8"
            readingIds := ["R.SYN.LUKE.18.1-8.PERSISTENCE"]
            role :=
              "The widow's repeated petition makes delay in receiving judgment part of the problem the appellant faces."
            kind := .thematicParallel } ]
      formalStatement :=
        "Take the earliest filing to be notice time plus preparation time. A timely filing exists exactly when that date is at or before filing close, earliest filing plus service is at or before the cutoff, and reviewer readiness plus service is also at or before the cutoff."
      boundaryNote :=
        "Service begins at the later of filing and reviewer readiness. The model counts a decision posted exactly at the cutoff as timely."
      flipsUnderReadings := ["R.PREMX.GOV.STRICT_LT_DUE_CUTOFF"] }

  , { id := "K.INS.037"
      domain := .institutionsAndSafeguarding
      title := "Loyalty strictly beats every betrayal plan below an exact gain threshold"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.GameTheoryOfTrustAndBetrayal.Contract.strict_loyalty_iff
      dependsOn := ["K.INS.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.FORGIVING_DP_DETERRENCE"
            readingIds := ["R.PREM.SAFE.FORGIVING_DP_AUDIT"]
            role :=
              "The audit premise identifies detection and continuation value as incentive terms. Its forgiving sanction rule provides a comparison with termination here."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
            readingIds := ["R.EMPX.OSTROM.POLYCENTRIC_MONITORING"]
            role :=
              "Field accounts of monitoring and sanctions motivate distinguishing a breach from detection of that breach."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := ["R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP"]
            role :=
              "The contrast between professed loyalty and costly cooperative conduct helps specify the behavior represented by honoring a round."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In the repeated contract, honoring every round is strictly better than every other plan exactly when the gain from one breach is below the discount factor times detection probability times the value of the continuing honest relationship."
      boundaryNote :=
        "Detection terminates future rents. The current breach gain is paid even if detection occurs. At equality the strict preference over every alternative fails."
      flipsUnderReadings := [] }

  , { id := "K.INS.038"
      domain := .institutionsAndSafeguarding
      title := "A protective civic equilibrium requires lawful dissent and enough accessible places"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.PluralismAndCivicCoexistence.Compact.exists_protective_equilibrium_iff
      dependsOn := ["K.PER.006", "K.INS.016"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.HALL_NONFUNGIBLE_MATCHING"
            readingIds := ["R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH"]
            role :=
              "The matching premise requires a separate eligible seat for each protected person and supplies the interpretation of the local capacity tests."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.WP.JER.29.4-7"
            readingIds := ["R.OTWP.JER29.DIASPORA_COMMON_GOOD_SOLIDARITY"]
            role :=
              "The instruction to seek the welfare of the city of exile gives a setting for common protection across religious difference."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.6.1-7"
            readingIds := ["R.JA.ACTS6.MINORITY_EMPOWERMENT_SAFEGUARDING"]
            role :=
              "The overlooked Hellenist widows show why the test asks which particular members can reach provision."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a finite citizenry, a coalition that guarantees protection and is in Nash equilibrium exists exactly when every declaration, including silence, is lawful for each citizen and every pool of seats is large enough for all vulnerable citizens who can be confined to it under willing pledges."
      boundaryNote :=
        "A willing participant's benefit covers the cost of pledging. The capacity test uses each person's possible declarations with all pressure levers closed and requires distinct places for those protected."
      flipsUnderReadings := [] }

  /- History and canon -/
  , { id := "K.HIS.017"
      domain := .historyAndCanon
      title := "A duty amounts to a tendency that survives every applicable lawful sample"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.HermeneuticsAndGenreTyping.covenant_iff_robust_proverb
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.WP.PROV.22.6"
            readingIds :=
              ["R.OTWP.PROV22.WISDOM_MAXIM_FORMATION",
               "R.OTWP.PROV22.IRONIC_INDULGENCE_WARNING"]
            role :=
              "The competing readings of the training maxim illustrate why a wisdom saying needs its own criterion for application."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.TH.LEV.19.33-36"
            readingIds := ["R.OTTH.LEV.19.33-36.HOLINESS"]
            role :=
              "The commands about resident foreigners and honest measures give cases where an individual breach matters even in a largely compliant community."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.CR.JAS.1.26-27"
            readingIds := ["R.CR.JAS1.RELIGION_TESTED_BY_VULNERABLE_CARE"]
            role :=
              "The reference to care for widows and orphans supplies a concrete condition against which professed religious practice is tested."
            kind := .textualWitness } ]
      formalStatement :=
        "A context accepts the duty from a to b exactly when a occurs in some lawful state and, in every finite lawful sample containing an a, more a cases satisfy b than fail it."
      boundaryNote :=
        "A singleton sample exposes any lawful breach. Requiring a lawful trigger prevents a duty from passing vacuously. A majority in just one survey gives a weaker test."
      flipsUnderReadings := [] }

  , { id := "K.HIS.018"
      domain := .historyAndCanon
      title := "A common source can produce either positive or negative association between reports"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Extensions.HistoricalTestimonyAndChainOfWitness.fork_opposite_associations
      dependsOn := ["K.HIS.003"]
      sourceBindings :=
        [ { sourceId := "SRC.HIS.1CLEMENT"
            readingIds := []
            role :=
              "Clement directs Corinthian readers back to Paul's earlier letter, identifying a source that can inform more than one later report."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.POLYCARP.PHIL"
            readingIds := []
            role :=
              "Polycarp explicitly recalls Paul's teaching and letters to the Philippians, another case of named literary dependence."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JOHN.21.24"
            readingIds :=
              ["R.GA.JOHN21.24.EYEWITNESS_AUTHOR",
               "R.GA.JOHN21.24.EDITORIAL_ENDORSEMENT"]
            role :=
              "The witness and the plural attestation raise the question of what later speakers received from the earlier one."
            kind := .textualWitness } ]
      formalStatement :=
        "There is a binary source of interior probability and a pair of report channels for which branching twice through the first channel gives joint affirmative mass 3/64 above the product of the marginals. Branching through the two different channels gives joint mass 3/64 below that product."
      boundaryNote :=
        "The branches are independent conditional on their common source. Averaging over that source can change both the size and the sign of the marginal association."
      flipsUnderReadings := [] }

  , { id := "K.HIS.019"
      domain := .historyAndCanon
      title := "Two marginal testimony factors multiply exactly when their dependence corrections cancel"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.HistoricalTestimonyAndChainOfWitness.marginal_product_exact_iff
      dependsOn := ["K.HIS.018"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "The two readings specify different ways to generate a second report given the first."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.TACITUS.ANN.15.44"
            readingIds :=
              ["R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS",
               "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY"]
            role :=
              "The readings disagree over the route by which Tacitus received the tradition. That route matters to the conditional probability of another attestation."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JA.JOHN.5.31-47"
            readingIds := ["R.JA.JOHN5.MULTI_WITNESS_CORROBORATION"]
            role :=
              "The passage distinguishes several types of witness. Counting them leaves their conditional relationships to be specified."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let mH and mR be the marginal probabilities of a second yes under hypotheses H and R, and cH and cR the respective rates after a first yes. If R gives two affirmatives positive joint probability, the joint likelihood ratio equals the product of the marginal ratios exactly when H assigns zero probability to a first yes or cH × mR = cR × mH."
      boundaryNote :=
        "Independence under both models suffices. Dependence under both can also satisfy the equality, so a matching product alone cannot establish independence."
      flipsUnderReadings := [] }

  /- Identity and finality -/
  , { id := "K.FIN.013"
      domain := .identityAndFinality
      title := "A common settlement date exists at N exactly when all first arrivals are bounded by N"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Extensions.EschatologicalConvergenceModels.deadline_iff_firstHit_bounded
      dependsOn := ["K.FIN.011"]
      sourceBindings :=
        [ { sourceId := "SRC.HIS.ORIGEN.DEPRINC"
            readingIds := ["R.HIS.ORIGEN.PEDAGOGICAL_APOKATASTASIS"]
            role :=
              "Origen's account of restoration through instruction motivates distinguishing an end reached by each person from a timetable shared by all."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.EPH.1.9-10"
            readingIds :=
              ["R.ER.EPH1.RECAPITULATION_UNIVERSAL",
               "R.ER.EPH1.RECAPITULATION_SOVEREIGN_ORDER"]
            role :=
              "The readings differ over what is gathered into unity. Applying the time bound requires specifying the target set."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := ["R.ER.1COR15.UNIVERSAL_VIVIFICATION", "R.ER.1COR15.TAGMA_RESTRICTED"]
            role :=
              "Paul's ordering of groups motivates distinguishing the scope of a final state from the order of entry."
            kind := .textualWitness } ]
      formalStatement :=
        "Suppose everyone eventually reaches a set that the time step carries into itself. Everyone is in it at every date from N onward exactly when each person's first entry occurs by N."
      boundaryNote :=
        "Closure turns an individual first arrival into lasting membership. With an unbounded range of first arrival times, each person can reach the set while every common finite deadline fails."
      flipsUnderReadings := [] }

  , { id := "K.FIN.014"
      domain := .identityAndFinality
      title := "Everyone can enter within one step while no date begins lasting settlement"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Extensions.EschatologicalConvergenceModels.alternating_entry_without_absorption
      dependsOn := ["K.FIN.013"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
            readingIds := ["R.PREM.H4.OSCILLATION"]
            role :=
              "The oscillation premise supplies the interpretation of leaving a state that has already been reached."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.HEB.10.26-31"
            readingIds := ["R.ER.HEB10.IRREVERSIBLE_APOSTASY", "R.ER.HEB10.MEANS_OF_PERSEVERANCE"]
            role :=
              "The warning about deliberate apostasy makes persistence after an earlier response a separate interpretive question."
            kind := .textualWitness } ]
      formalStatement :=
        "When the Boolean state switches at every step, each of the two starting states reaches true by time one. At every date one of the two is false, so there is no date from which both remain true."
      boundaryNote :=
        "The example violates closure of the target under the next step. Even a uniform bound on first entry leaves open what happens after arrival."
      flipsUnderReadings := [] }

  , { id := "K.FIN.015"
      domain := .identityAndFinality
      title := "With seals disabled, a strict cap gives almost-sure reconciliation under either seal policy"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.hinge4_disabled_seals_block_cessation_under_either_policy
      dependsOn := ["K.HNG.023"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H4.FINITE_RESISTANCE_CAP"
            readingIds := ["R.PREM.H4.UNIFORM_CAP"]
            role := "Supplies the strict uniform bound on remaining open."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
            readingIds := ["R.PREM.H4.VOLUNTARY_ONLY", "R.PREM.H4.UNRESTRICTED_SEAL"]
            role :=
              "These are the two assessment policies quantified over when invitations cannot authorize a seal."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H4.HARDENING_CLOSES_ASSENT"
            readingIds := ["R.PREM.H4.HARDENING"]
            role :=
              "Hardening replaces the uniform-cap dynamics and can close the opportunity for assent."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MATH.MEASURE_ZERO_VS_IMPOSSIBILITY"
            readingIds := ["R.PREMX.MATH.MEASURE_ZERO_NONEMPTY_POSSIBILITY"]
            role := "Distinguishes a null exceptional set from an empty exceptional set."
            kind := .formalPremise } ]
      formalStatement :=
        "Suppose the profile disables seals and sets a uniform cap with numerator below denominator. If open sets are measurable, actual stay probabilities obey that cap and every invitation implements the seal setting, the evaluator returns almost-sure reconciliation and the mass of unreconciled lives is zero."
      boundaryNote :=
        "Both assessment policies give this result with permissions disabled. Measure zero permits exceptional lives. The bound concerns the chance of remaining open conditional on being open."
      flipsUnderReadings := ["R.PREM.H4.HARDENING"]
      isKernelMeta := true
      role := .kernelMeta }

  /- Mathematics and information -/
  , { id := "K.MAT.043"
      domain := .mathematicsAndInformation
      title := "Removing ruled-out readings and adjoining them form a Galois connection"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.PhilologyLattice.philology_galois_connection
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := ["R.OT.GEN.1.1-3.ORDERING", "R.OT.GEN.1.1-3.EX_NIHILO", "R.PHIL.CG001.R1"]
            role :=
              "The finite Hebrew verb and the different analyses of the opening clause give distinct grammatical and material-origin questions for a classification."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.LENINGRADENSIS"
            readingIds := ["R.HISX.LENINGRADENSIS.POINTED_BASE"]
            role :=
              "The pointed Genesis text fixes the verb form against which a proposed grammatical parse can be tested."
            kind := .thematicParallel } ]
      formalStatement :=
        "For any fixed classification and candidate sets S and T, removing the ruled-out readings from S gives a subset of T exactly when S is contained in T together with all ruled-out readings."
      boundaryNote :=
        "The same classification is used on both sides. The set relation specifies how a supplied grammatical judgment acts on candidates. Making that judgment requires textual evidence."
      flipsUnderReadings := ["R.PHIL.CG001.R1"]
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.044"
      domain := .mathematicsAndInformation
      title := "Pruning retains both admissible and constrained readings already under consideration"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.PhilologyLattice.admissibleRestrict_preserves_admissible_and_constrained
      dependsOn := ["K.MAT.043"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.EXOD.3.14"
            readingIds := ["R.OT.EXOD.3.14.PRESENCE", "R.OT.EXOD.3.14.ASEITY"]
            role :=
              "The Hebrew promise supports the presence reading. Inferring independence from every cause requires a further premise, allowing the aseity reading to remain constrained."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.LXX.PENTA"
            readingIds :=
              ["R.HISX.LXX.PENTA.ONTOLOGICAL_NAME",
               "R.HISX.LXX.PENTA.COVENANTAL_PRESENCE"]
            role :=
              "The Greek rendering of the name supplies evidence for the ontological reading alongside the promise of presence in the commission."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.PROV.8.22-31"
            readingIds :=
              ["R.OT.PROV.8.22-31.PERSONIFICATION",
               "R.OT.PROV.8.22-31.CREATED_WISDOM",
               "R.OT.PROV.8.22-31.ETERNAL_LOGOS"]
            role :=
              "The voice of Wisdom admits personification. Identifying that speaker with the Son adds an interpretive condition."
            kind := .thematicParallel } ]
      formalStatement :=
        "If a reading belongs to the starting set and the oracle marks it linguistically admissible or linguistically constrained, it belongs to the restricted set."
      boundaryNote :=
        "Retention leaves the original constraint in force. The result supplies neither an ordering between surviving readings nor new members of the starting set."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.045"
      domain := .mathematicsAndInformation
      title := "Successful dependency peeling certifies the absence of directed cycles"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.EpistemicFoundations.kahnPeel_acyclic
      dependsOn := ["K.MAT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.CAUSAL_DAG_ACYCLICITY_PROVENANCE"
            readingIds := ["R.PREMX.MATH.ACYCLIC_RANKED_PROVENANCE"]
            role :=
              "The ranked-provenance premise explains why a dependency must point consistently along an order."
            kind := .formalPremise } ]
      formalStatement :=
        "For a list of conclusions with distinct identifiers, if Kahn's algorithm succeeds from an empty processed set and empty order with fuel equal to the list length, no identifier has a nonempty dependency path back to itself."
      boundaryNote :=
        "The successful order places each prerequisite before its dependent. Distinct identifiers keep these positions unambiguous, irrespective of the input list's display order."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.046"
      domain := .mathematicsAndInformation
      title := "Positive evidence factors can reverse the favored hypothesis twice"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.EpistemicFoundations.bayesian_updating_nonmonotone_double_reversal
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role := "The sharp update fixes the odds after each specified observation."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.HUME.ENQUIRY.10"
            readingIds :=
              ["R.HISX.HUME.ENQUIRY.10.CONDITIONAL_LIKELIHOOD",
               "R.HISX.HUME.ENQUIRY.10.PRIOR_SKEPTICISM"]
            role :=
              "Hume's balancing of testimony and error distinguishes the initial odds from the strength of an additional report."
            kind := .thematicParallel } ]
      formalStatement :=
        "Starting from odds of one, likelihood factors of 3, 1/6 and 4 successively give odds of 3, 1/2 and 2. All factors are strictly positive and the favored side changes twice."
      boundaryNote :=
        "The factors in the witness multiply sequentially. The example establishes a possible sequence of updates. Applying those numbers to actual reports would require their conditional likelihoods."
      flipsUnderReadings := [] }

  , { id := "K.MAT.047"
      domain := .mathematicsAndInformation
      title := "A positive chance of copying strictly reduces the two-report likelihood ratio"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.EpistemicFoundations.copied_joint_lr_strictly_below_independent
      dependsOn := ["K.HIS.019"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.LATENT_COPY_MIX", "R.PREM.EPIST.INDEPENDENT_WITNESSES"]
            role :=
              "The copying branch reuses one affirmative report. The independent reading sets its weight to zero."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.P66.P75"
            readingIds := ["R.HIS.P66P75.COPY_DEPENDENCE_BOUND"]
            role :=
              "The manuscript reading treats agreement through shared ancestry as dependent evidence."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.SINAITICUS.VATICANUS"
            readingIds := ["R.HIS.SINAITICUS_VAT.EXPANSION_DETECTABILITY"]
            role :=
              "The two codices preserve observable textual agreements. Translating an agreement into a likelihood ratio requires a transmission model."
            kind := .textualWitness } ]
      formalStatement :=
        "For rational c, p and q with 0 < c ≤ 1 and 0 < q < p, the joint likelihood ratio with copying weight c is strictly below (p/q)². A model with single-report weight x assigns joint weight cx + (1-c)x²."
      boundaryNote :=
        "Both hypotheses use the same copying weight. At c = 1 the joint ratio is p/q. At c = 0 the independent square is recovered."
      flipsUnderReadings := ["R.PREM.EPIST.INDEPENDENT_WITNESSES"] }

  , { id := "K.MAT.048"
      domain := .mathematicsAndInformation
      title := "Primary Colossians 1:15-20 readings compile through ReadingBridge to flip the executable Hinge 3 verdict"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.primary_scripture_col1_flips_hinge3_verdict
      dependsOn := ["K.HNG.031"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"]
            role :=
              "The two rival primary-source readings of Colossians 1:15-20 are compiled directly from the neutral calibration base via ReadingBridge and drive opposite executable Hinge 3 verdicts."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role :=
              "Target formal Hinge 3 premise projected by R.ER.COL1.CREATOR_SUPREMACY during reading-driven profile compilation."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
            readingIds := ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
            role :=
              "Target formal Hinge 3 premise projected by R.ER.COL1.WISDOM_FIRST_AGENT during reading-driven profile compilation."
            kind := .formalPremise } ]
      formalStatement :=
        "Compiling a profile from neutralCalibrationBase with only R.ER.COL1.CREATOR_SUPREMACY succeeds and evaluates Hinge 3 to creatorFavored. Compiling with only R.ER.COL1.WISDOM_FIRST_AGENT succeeds and evaluates Hinge 3 to commissionedAgentFavored. Activating both readings simultaneously is rejected with an error."
      boundaryNote :=
        "Kernel meta-verification proving non-circular reading-to-verdict compilation through ReadingBridge and LogicEngine rather than reverse-derived numeric fields. Choosing between the two exegetical readings remains outside the compiler."
      flipsUnderReadings := ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"]
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.049"
      domain := .mathematicsAndInformation
      title := "Two-pass Hinge 3 reading compilation is order-independent and rejects conflicting prerogative bundles"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.hinge3_commissioned_alone_and_penalty_plus_prerogative
      dependsOn := ["K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role :=
              "Supplies the Pass 1 positive incarnation bit penalty whose resolved value sets the Pass 2 prerogative clearing threshold."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role :=
              "Supplies the calibrated prerogative factor of 13. It clears the three-bit threshold of 8."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
            readingIds := ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
            role :=
              "Relational Pass 2 reading that compiles alone to commissionedAgentFavored with posterior odds 1/13 and conflicts with PREROGATIVE_CLEARS_PENALTY."
            kind := .formalPremise } ]
      formalStatement :=
        "Compiling R.PREM.H3.COMMISSIONED_AGENT_SUFFICES alone yields commissionedAgentFavored with Hinge 3 posterior odds 1/13. Compiling R.PREM.H3.INCARNATION_PENALTY_BITS together with R.PREM.H3.PREROGATIVE_CLEARS_PENALTY in either input order yields creatorFavored with posterior odds 13/8. Combining PREROGATIVE_CLEARS_PENALTY and COMMISSIONED_AGENT_SUFFICES returns an error."
      boundaryNote :=
        "Kernel meta-verification certifying order-independence of the two-pass profile compiler (Pass 1 independent axis settings, Pass 2 relational thresholds) and explicit rejection of contradictory Hinge 3 reading bundles."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.050"
      domain := .mathematicsAndInformation
      title := "Primary Scripture, historical, and empirical readings flip all five expanded LogicEngine axes"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.expanded_axes_primary_reading_flips
      dependsOn := ["K.MAT.048"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := ["R.OT.GEN.1.1-3.EX_NIHILO"]
            role :=
              "Creation ex nihilo projects via ReadingBridge to well-founded ontological grounding."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.BGV.2003"
            readingIds := ["R.EMP.BGV.QUANTUM_BOUNCE"]
            role :=
              "Quantum-bounce cosmology projects to an open brute/infinite-regress ontology state."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role :=
              "Covert consciousness in behaviorally unresponsive patients projects to open underdetermined AI/moral standing."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HIS.TACITUS.ANN.15.44"
            readingIds := ["R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"]
            role :=
              "Independent hostile Roman confirmation projects to independent-witness testimony mode."
            kind := .textualWitness } ]
      formalStatement :=
        "Compiling primary-source readings through ReadingBridge flips all five expanded LogicEngine axes: Ontology Ground (Gen 1:1-3 ex nihilo vs BGV bounce), Modal Creation (Al-Ghazali vs strict simplicity), Personal Identity (1 Cor 15 somatic continuity vs bereavement baseline), Testimony Dependence (P66/P75 copy bound vs Tacitus independent witness), and AI Standing (Bodien 2024 CMD vs reflex-threshold caution)."
      boundaryNote :=
        "Kernel meta-verification proving live non-vacuous execution across all 13 LogicEngine axes and 284 ReadingBridge projections."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  /- Governing hinges -/
  , { id := "K.HNG.029"
      domain := .governingHinges
      title := "A k-bit suffix code distinguishes n restorer designs exactly when n is at most 2^k"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.restorer_suffix_capacity_lower_bound
      dependsOn := ["K.HNG.004", "K.MAT.008"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.H1.RESTORER.CODE"
            readingIds := ["R.PREMX.H1.INDEPENDENT_INDEX", "R.PREMX.H1.DERIVED_RESTORER"]
            role :=
              "An independently variable restorer design requires a k-bit index, forcing n <= 2^k. Deriving the restorer from a fixed rule changes how many alternatives require distinct codes."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role :=
              "Provides the dyadic description-length framework in which distinguishing n specifications requires at least log2(n) bits."
            kind := .formalPremise } ]
      formalStatement :=
        "For natural numbers n and k, an injective k-bit suffix code from Fin n into Fin (2^k) exists if and only if n <= 2^k. Whenever 2^k < n, no injective k-bit code exists."
      boundaryNote :=
        "The capacity bound isolates the finite-code requirement for indexing n independently distinct restorer specifications. It does not by itself separate an impersonal causal law from a personal pledge-owning mind; that separation is proved separately in K.HNG.038."
      flipsUnderReadings := ["R.PREMX.H1.DERIVED_RESTORER"] }

  , { id := "K.HNG.030"
      domain := .governingHinges
      title := "Fixed mortal cost probabilities permit every nonnegative rational resolution factor"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.free_resolution_extension
      dependsOn := ["K.HNG.009", "K.HNG.010"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.H2.OBSERVATION.BRIDGE"
            readingIds := ["R.PREMX.H2.MORTAL_MARGINAL", "R.PREMX.H2.MATCHED_FORECASTS"]
            role :=
              "The mortal-marginal reading leaves the later split free. Matched forecasts can constrain a specified observable endpoint when the hypotheses actually supply them."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.WU.PTG.2019"
            readingIds := []
            role :=
              "The synthesis estimates reported growth among living trauma survivors. Its measured endpoint belongs to the mortal distribution."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.WU.WENCHUAN.JOINT.2016"
            readingIds := ["R.EMPX.WU.WENCHUAN.COEXISTING_DISTRESS_AND_GROWTH"]
            role :=
              "The joint survey observed growth alongside PTSD in some of the same survivors, so an indication of growth need not mark resolution of distress."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.SHIH.TRAUMA.CENTER.2010"
            readingIds := []
            role :=
              "Follow-up after hospitalization measures persistent PTSD and depression at six and twelve months, specifying the observation horizon."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.GHATALIA.CONTROL.RESPONSE.2016"
            readingIds := ["R.EMPX.GHATALIA.SUBTYPE_CONTROL_REGRESSION_BASELINE"]
            role :=
              "Observed responses in oncology control arms illustrate the need for a matched baseline even for a recovery endpoint observable during life."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"
            readingIds := ["R.PREM.H5.POSTMORTEM_UNOBSERVED", "R.PREM.H5.POSTMORTEM_OBSERVED"]
            role :=
              "Observing a later outcome gives a different event to score. Leaving it unobserved preserves the mortal marginals and permits the range of extensions."
            kind := .formalPremise } ]
      formalStatement :=
        "Fix rational mortal cost probabilities g and n in (0,1]. For every nonnegative rational r there are joint cost-and-resolution probabilities x and y with 0 ≤ x ≤ g and 0 < y ≤ n such that (x/g)/(y/n) = r and x/y = (g/n)r."
      boundaryNote :=
        "Allocate x = gr/(1+r) and y = n/(1+r) to the resolved cells. The remaining masses preserve both mortal marginals. Bounding r therefore requires an additional forecast linking a mortal observation to final resolution."
      flipsUnderReadings := ["R.PREM.H5.POSTMORTEM_OBSERVED"] }

  , { id := "K.HNG.031"
      domain := .governingHinges
      title := "Mediation of every created being excludes a created mediator under self-exclusion"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.universal_mediation_iff
      dependsOn := ["K.CHR.013"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.1.1-18"
            readingIds := ["R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN1.COMMISSIONED_AGENT", "R.PHIL.CG006.R1"]
            role :=
              "The prologue's 'all things' and 'through him' motivate the universal premise. A created-agent interpretation must account for whether the mediator is included."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT", "R.PHIL.CG009.R1"]
            role :=
              "The scope of 'all things' alongside 'firstborn' matters to placing the mediator among the things created."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.8.6"
            readingIds := ["R.ER.1COR8.SHEMA_INCLUSION", "R.ER.1COR8.SUBORDINATE_AGENT"]
            role :=
              "Paul distinguishes the one from whom all things come and the one through whom they come, supplying a second Greek mediation formula."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.PHILO.CHER.127"
            readingIds := ["R.HISX.PHILO.CHER.COSMIC_INSTRUMENT_PRECEDENT"]
            role :=
              "Philo distinguishes God as cause and the Logos as the instrument through which the cosmos was made. This gives the preposition an attested instrumental use."
            kind := .textualWitness } ]
      formalStatement :=
        "Fix a mediator s that does not mediate its own coming-to-be. Then s mediates every created being exactly when s is uncreated and mediates every created being distinct from s."
      boundaryNote :=
        "The forward direction applies the universal statement to s itself if s is created. A reading restricted to all other beings changes that quantifier's range."
      flipsUnderReadings :=
        [ "R.GA.JOHN1.COMMISSIONED_AGENT"
        , "R.ER.COL1.WISDOM_FIRST_AGENT"
        , "R.PHIL.CG006.R1"
        , "R.PHIL.CG009.R1" ] }

  , { id := "K.HNG.032"
      domain := .governingHinges
      title := "Two report rates determine sharp lower and upper bounds on their overlap"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.two_report_overlap_iff
      dependsOn := ["K.HIS.018"]
      sourceBindings :=
        [ { sourceId := "SRC.HISX.KEFAR.OTHNAY.AKEPTOUS"
            readingIds := ["R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"]
            role :=
              "Akeptous's table dedication addresses Jesus Christ as God. It defines one observable form of worship in a reception study."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.POXY.1786"
            readingIds := ["R.HISX.POXY.1786.TRIADIC_SUNG_RECEPTION"]
            role :=
              "The notated hymn coordinates Father, Son and Holy Spirit. A sung formula is a second observable whose overlap with dedicatory practice requires joint data."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.ALEXAMENOS.GRAFFITO"
            readingIds := ["R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"]
            role :=
              "The ca. 200 CE Palatine graffito independently attests hostile Roman recognition of Christian worship directed to a crucified theos."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.INDEPENDENT_WITNESSES", "R.PREM.EPIST.LATENT_COPY_MIX"]
            role :=
              "Independence selects one joint mass. Shared transmission makes a different overlap possible at the same two rates."
            kind := .formalPremise } ]
      formalStatement :=
        "A nonnegative four-cell table of total mass one with affirmative marginals p and q and joint affirmative mass t exists exactly when max(0,p+q-1) ≤ t ≤ min(p,q)."
      boundaryNote :=
        "Once t is chosen, the other masses are p-t, q-t and 1-p-q+t. Independence chooses t = pq. Marginal rates alone leave the entire stated interval feasible."
      flipsUnderReadings := [] }

  , { id := "K.HNG.033"
      domain := .governingHinges
      title := "Revising a forecast and its code changes Creator-to-agent odds by an exact multiplier"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.revised_model_odds_ratio
      dependsOn := ["K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.NEUTRAL_BITS", "R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role :=
              "Specifies which model pays for additional description length and how the bit difference enters the odds."
            kind := .formalPremise }
        , { sourceId := "SRC.HIS.IGNATIUS.EPH"
            readingIds :=
              ["R.HIS.IGNATIUS_EPH.INCARNATE_GOD",
               "R.HIS.IGNATIUS_EPH.RHETORICAL_AGENCY"]
            role :=
              "The competing readings of Ignatius's divine address identify a datum for which the two models can revise their forecasts."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.ELSAESSER.2021"
            readingIds :=
              ["R.EMP.ELSAESSER.BEREAVEMENT_BASELINE",
               "R.EMP.ELSAESSER.PHYSICAL_RESTORATION_GAP"]
            role :=
              "The selected bereavement survey describes reported experiences. The distinction between such a report and physical restoration matters when defining a vindication forecast."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.REES.WIDOWHOOD.1971"
            readingIds := ["R.EMPX.REES.WIDOWHOOD_NONPATHOLOGICAL_BASELINE"]
            role :=
              "Rees's defined widowhood cohort supplies a comparison for the frequency of sensed presence. It provides data for a report baseline, leaving the two models' code lengths to be specified."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For the same dossier, divide each model's revised likelihood by its original likelihood. Revised Creator-to-agent odds equal the original odds times the Creator's likelihood gain divided by the agent's gain, times 2^ka/2^kc, where ka and kc are the respective added agent and Creator bits."
      boundaryNote :=
        "Both inquiries supply positive likelihoods. Equal code additions cancel from the multiplier, and equal relative likelihood gains leave only the change in coding weights."
      flipsUnderReadings := [] }

  , { id := "K.HNG.034"
      domain := .governingHinges
      title := "A uniform scalar advantage for assent with vanishing error and slack forces almost-sure settlement"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.guise_of_the_good_tail_settlement
      dependsOn := ["K.HNG.022"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.H4.AGENCY.ORDER"
            readingIds := ["R.PREMX.H4.SCALAR_MARGIN", "R.PREMX.H4.AUTONOMY_MAXIMAL"]
            role :=
              "The scalar-margin reading supplies the uniform continuation-value gap delta > 0. The autonomy-maximal reading rejects scalar comparability and exits this theorem's hypotheses."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.JOHN.12.32"
            readingIds :=
              ["R.GA.JOHN12.32.UNIVERSAL_RESTORATION",
               "R.GA.JOHN12.32.NON_COERCIVE_UNIVERSAL_OFFER"]
            role :=
              "The readings distinguish drawing everyone into settled communion from extending a non-coercive offer that remains open to refusal."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.2COR.5.18-21"
            readingIds := ["R.ER.2COR5.OFFER_AND_APPEAL"]
            role :=
              "The appeal to be reconciled frames non-coercive invitation alongside the hearer's response."
            kind := .textualWitness } ]
      formalStatement :=
        "With measurable open and non-assent events, clear invitations after T0, a uniform scalar continuation-value advantage delta > 0 up to perceptual error epsilon_t, and choice slack eta_t, conditional non-assent probabilities satisfy p_t * (delta - 2 * epsilon_t) <= eta_t for all t >= T0. As epsilon_t and eta_t vanish, both p_t and stayChance tend to zero and the event of remaining permanently unsettled has measure zero."
      boundaryNote :=
        "Convergence requires no hardcoded uniform cap on stayChance, but it does require a uniform scalar value gap delta > 0 plus vanishing perceptual error and decision slack. The theorem proves measure-zero perpetual openness (settlement), leaving distinct terminal states open when seals are permitted; rejecting scalar comparability yields the countermodel in K.HNG.039."
      flipsUnderReadings := ["R.PREMX.H4.AUTONOMY_MAXIMAL"] }

  , { id := "K.HNG.035"
      domain := .governingHinges
      title := "Survival in both hazard directions requires a response that distinguishes them"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.feedback_optimal_iff
      dependsOn := ["K.BIO.012"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.COX.CIP.2006"
            readingIds := []
            role :=
              "All six examined children with congenital pain insensitivity had oral biting injuries, giving a concrete cost of impaired warning."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.LI.CIPA.2019"
            readingIds := []
            role :=
              "The cohort records fever-related harms as well as injuries in congenital pain insensitivity with anhidrosis. Thermoregulatory impairment complicates attribution to pain alone."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.ZHANG.HAGA.2014"
            readingIds := []
            role :=
              "Fractures in 59 of 91 assembled cases document a skeletal hazard that protective action can address."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.YAGEV.CIPA.1999"
            readingIds := []
            role :=
              "Corneal ulceration in seven of fifteen children extends the clinical evidence to a distinct form of injury."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BERTHIER.ASYMBOLIA.1988"
            readingIds := []
            role :=
              "Retained sensory detection with absent withdrawal in six selected patients distinguishes detecting a stimulus from acting to avoid it."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.ABBOTT.INSOLE.2019"
            readingIds := ["R.EMPX.ABBOTT.NONPAINFUL_ALERT_PARTIAL_SUBSTITUTE"]
            role :=
              "Nonpainful pressure alerts provide a tested example of protective information delivered through an alternative channel."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Suppose an incorrect action causes damage greater than the repair budget and each of two opposite hazards occurs at least once. A Boolean policy saves every exposure exactly when it selects the safe action for each direction."
      boundaryNote :=
        "The policy can use a direction signal alone. The model tests whether the response distinguishes hazards. The presence, quality and duration of experienced pain require further observations."
      flipsUnderReadings := [] }

  , { id := "K.HNG.036"
      domain := .governingHinges
      title := "Fixed acute survival counts do not logically entail post-protective or mortal residual outcomes"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.acute_marginals_do_not_entail_residuals
      dependsOn := ["K.HNG.035", "K.HNG.040"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.CROOK.PREDATION.2014"
            readingIds :=
              ["R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN",
               "R.EMPX.CROOK.ACUTE_SURVIVAL_LEAVES_RESIDUALS_OPEN"]
            role :=
              "The injured-squid predator trial supplies the two acute survival fractions (36/80 and 15/80) held fixed across all eight constructions."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.VANDEKAMP.PARASITOIDS.2018"
            readingIds := ["R.EMPX.VANDEKAMP.PREHUMAN_PARASITOID_EXPLOITATION"]
            role :=
              "Fossil parasitism attests a prehuman setting for the host episode. Inferring the host's phenomenal state would require further evidence."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.EXLINE.GOD.DESIRE.2026"
            readingIds := ["R.EMPX.EXLINE.HYPOTHETICAL_APPROACH_OPENNESS"]
            role :=
              "Reported willingness to approach in an imagined encounter bears on openness at interview. A completed lifetime of willing nonbelief is a distinct endpoint."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.LUHRMANN.PRESENCE.2021"
            readingIds := ["R.EMPX.LUHRMANN.CULTURAL_MODULATION_OF_PRESENCE"]
            role :=
              "Cultural and cognitive variation in reported spiritual presence matters to interpreting an absence of reports over the observation period."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "An 80-row model fixes acute survivors at 36 with sensitization and 15 with sensitization blocked. For each of the eight Boolean triples (p, c, h), every row realizes the specified combination of post-protective parasitoid pain, post-protective catastrophe pain, and full-lifetime willing nonbelief at death."
      boundaryNote :=
        "The counts 36/80 = 9/20 and 15/80 = 3/16 are linked directly to the registered Crook et al. (2014) record by K.HNG.040. The theorem witnesses logical non-entailment between acute survival marginals and post-protective or mortal endpoints; it supplies no frequencies and leaves biological feasibility of any particular stopping rule an empirical question."
      flipsUnderReadings := [] }

  , { id := "K.HNG.037"
      domain := .governingHinges
      title := "An event identifies the reserve weight exactly when the component forecasts differ on it"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.reserve_identifiability
      dependsOn := ["K.HNG.025", "K.HNG.036"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
            readingIds := ["R.PREM.H5.POSITIVE_RESERVE"]
            role :=
              "The reserve weight is the proportion assigned to the nonselective biological law."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
            readingIds := ["R.PREM.H5.ZERO_RESERVE"]
            role :=
              "The selective-only forecast supplies the zero-reserve endpoint against which a nonzero reserve can be compared."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.BENTON.2022"
            readingIds :=
              ["R.EMP.BENTON.SELECTIVE_PREVENTION_COLLAPSE",
               "R.EMP.BENTON.NONSELECTIVE_CREATION_RESERVE"]
            role :=
              "Fossil-calibrated animal chronology frames the exposure interval to which competing prevention forecasts would assign event probabilities."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For two fixed probability laws, every mixture weight gives the same probability on an event where the laws agree. On an event where their probabilities differ, two weights give the same mixture probability exactly when the weights are equal."
      boundaryNote :=
        "The mixture probability is linear in the reserve weight. A discriminating event identifies it from the exact event probability and known component forecasts. Counts from a finite sample still carry sampling uncertainty."
      flipsUnderReadings := [] }

  , { id := "K.HNG.038"
      domain := .governingHinges
      title := "Impersonal causal power alone excludes ultimate-source pledges, covenants, testimony, and owed duties"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.causal_power_does_not_entail_pledge_ownership
      dependsOn := ["K.HNG.004", "K.HNG.029"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.H1.PRODUCTION"
            readingIds := ["R.PREMX.H1.CONCRETE_PRODUCER", "R.PREMX.H1.PRIMITIVE_GROUND"]
            role :=
              "The concrete-producer reading rules out causally inert abstract value, yet still leaves an impersonal causal law open alongside a personal mind."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H1.SOURCE_OWNERSHIP"
            readingIds := ["R.PREM.H1.PERSONAL_OWNER"]
            role :=
              "Supplies the independent intentional-agency premise assigning at least one voice in the dialogue to the ultimate source."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.PLATO.REPUBLIC"
            readingIds := ["R.HISX.PLATO.REPUBLIC.GOOD_AS_GROUND"]
            role :=
              "The Form of the Good provides a classical impersonal ground distinct from a pledge-owning speaker."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.ARISTOTLE.METAPHYS"
            readingIds := ["R.HISX.ARISTOTLE.METAPHYS.FINAL_CAUSE"]
            role :=
              "Aristotle's unmoved mover illustrates causal or teleological explanation without reciprocal covenantal address."
            kind := .textualWitness } ]
      formalStatement :=
        "In any Dialogue structure, if no voice is owned by the ultimate source (every voice has owner different from none), then for every incident e, bearer b, performance predicate, and time, the ultimate source neither promised, entered a covenant, testified, nor owes a duty to b on e."
      boundaryNote :=
        "Even when a concrete impersonal causal law satisfies Eleatic causal efficacy, lacking an ultimate-source-owned voice rules out reciprocal pledge ownership. Separating a concrete impersonal law from a personal mind therefore requires an independent voice-ownership or intentional-agency premise beyond causal power."
      flipsUnderReadings := ["R.PREM.H1.PERSONAL_OWNER"] }

  , { id := "K.HNG.039"
      domain := .governingHinges
      title := "Pareto-incomparable communion and self-rule make every refusal lottery maximal and permit steady refusal"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.pareto_incomparable_autonomy_countermodel
      dependsOn := ["K.HNG.022", "K.HNG.034"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.H4.AGENCY.ORDER"
            readingIds := ["R.PREMX.H4.AUTONOMY_MAXIMAL", "R.PREMX.H4.SCALAR_MARGIN"]
            role :=
              "The autonomy-maximal reading orders communion (1, 0) and self-rule (0, 1) coordinatewise so no distinct lottery dominates another; the scalar-margin reading replaces this partial order with a uniform scalar gap."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.MAXIMUS.AMBIGUA"
            readingIds := ["R.HISX.MAXIMUS.AMBIGUA.VOLUNTARY_MISUSE"]
            role :=
              "Maximus's account of voluntary refusal frames how an informed will can persist against communion when self-rule is valued incommensurably."
            kind := .textualWitness } ]
      formalStatement :=
        "Under the coordinatewise Pareto order on mixtures (1 - x, x) of communion (1, 0) and autonomous self-rule (0, 1), one lottery weakly dominates another if and only if x = y. Moreover, the point-mass steadyRefuser process satisfies stayChance = 1 at every date t."
      boundaryNote :=
        "This countermodel isolates the exact boundary of K.HNG.034: when communion and independent self-rule are Pareto-incomparable rather than scalarly ordered with a uniform positive margin, certain refusal (x = 1) is Pareto-maximal and stays open with probability one at every date even under clear invitations."
      flipsUnderReadings := ["R.PREMX.H4.SCALAR_MARGIN"] }

  , { id := "K.HNG.040"
      domain := .governingHinges
      title := "The 80-row Hinge 5 acute survival model matches the registered Crook et al. (2014) predator-trial fractions"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.HingeClosureFoundations.crook2014_matches_acute_survivors
      dependsOn := ["K.HNG.035"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.CROOK.PREDATION.2014"
            readingIds :=
              ["R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN",
               "R.EMPX.CROOK.ACUTE_SURVIVAL_LEAVES_RESIDUALS_OPEN"]
            role :=
              "Supplies the registered empirical sample fractions survival_injured = 9/20 and survival_injured_anesthesia = 3/16 directly verified against the 80-row acuteSurvivors model in the Lean kernel."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Looking up the registered quantitative bounds in SRC.EMPX.CROOK.PREDATION.2014 yields exact equality between survival_injured (9/20) and (acuteSurvivors true).card / 80 (36/80), and between survival_injured_anesthesia (3/16) and (acuteSurvivors false).card / 80 (15/80)."
      boundaryNote :=
        "Verified by kernel reduction against DDF.Sources.EmpiricalExtended. The identity ties the formal 80-row survival model directly to the registered empirical data points while leaving post-protective and mortal residuals unconstrained as proved in K.HNG.036."
      flipsUnderReadings := [] }

  /- Worldview arena -/
  , { id := "K.WVA.025"
      domain := .ontologyAndGround
      title := "Compatible creaturely perspectives extend uniquely once the unoccupied sites are specified"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Rivals.PanentheismAndCosmicMind.Interior.compatible_iff_unique_extension
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.PANENTHEISM_COSMIC_MIND"
            readingIds := ["R.PREMX.RIVAL.PANENTHEISTIC_INTERIOR_COSMOS"]
            role :=
              "The panentheist premise represents creatures by possibly overlapping regions of one larger divine life."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.TH.1KGS.8.27-30"
            readingIds := ["R.OTTH.1KGS.8.27-30.TEMPLE"]
            role :=
              "Solomon's prayer distinguishes the place of encounter from what can contain God. It supplies a comparison for the model's exterior to the embodied world."
            kind := .thematicParallel } ]
      formalStatement :=
        "In the interior model, a family of creaturely perspectives agrees on overlaps exactly when there is a unique global field that restricts to each perspective and equals a specified background outside the union of their sites."
      boundaryNote :=
        "Overlap agreement fixes the field on the embodied world. Fixing the background supplies the values at sites no creature occupies."
      flipsUnderReadings := [] }

  , { id := "K.WVA.026"
      domain := .institutionsAndSafeguarding
      title := "A deterministic civic law admits two answerable policies with distinct public outcomes"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Rivals.StoicVirtueAndDeterminism.compatibilist_witness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.STOIC_DETERMINISM_VIRTUE"
            readingIds := ["R.PREMX.RIVAL.STOIC_VIRTUE_SUFFICIENCY"]
            role :=
              "The Stoic premise locates responsibility in rational assent within an ordered course of events."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.EPICTETUS.ENCHIR"
            readingIds := ["R.HISX.EPICTETUS.ENCHIR.RESPONSIBLE_JUDGMENT"]
            role :=
              "Epictetus places judgment and impulse among the things that depend on us, motivating the model's distinction between faculty and circumstance."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.MARCUSAURELIUS.MED"
            readingIds := ["R.HISX.MARCUSAURELIUS.MED.COMMON_LOGOS"]
            role :=
              "The common logos of rational agents gives historical context to testing two faculties under a single civic law."
            kind := .textualWitness } ]
      formalStatement :=
        "From the same empty initial stock, right assent and its contrary each generate a unique course under the same law. Both faculties satisfy the model's answerability test at every date. After n encounters the first has accumulated n successful responses and the second zero."
      boundaryNote :=
        "Answerability tests sensitivity to opposed reasons and whether changing the faculty at the same impression could change the next state. Each path fixes its faculty throughout."
      flipsUnderReadings := [] }

  , { id := "K.WVA.027"
      domain := .personhoodAndRedress
      title := "Opposed projects leave a symmetric ordinal tribunal undecided about coercion"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Rivals.ExistentialismAndAbsurdism.intersubjective_hinge
      dependsOn := ["K.MND.019"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.RIVAL.EXISTENTIALISM_ABSURDISM"
            readingIds := ["R.PREMX.RIVAL.EXISTENTIAL_SILENT_PROJECT"]
            role :=
              "The existentialist premise distinguishes self-authored projects under silence from a norm with authority over conflicting projects."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
            readingIds := ["R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"]
            role :=
              "Free participation supplies the independent public standard in the second part of the result."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.PAUL.PHLM.8-21"
            readingIds := ["R.PAUL.PHLM.8-21.MANUMISSIVE_APPEAL"]
            role :=
              "Paul's stated preference for voluntary action over compulsion supplies a textual example of the distinction between the two practices."
            kind := .thematicParallel } ]
      formalStatement :=
        "Suppose one party strictly prefers compulsion and the other strictly prefers respect. Every anonymous, neutral tribunal using only rankings abstains. A public norm binds both parties to respect exactly when it permits all and only the practices whose proposed agreement is free."
      boundaryNote :=
        "The model has two practices. Allowing both leaves the disagreement unresolved. The norm admitting free agreement alone binds even the party who ranks compulsion first."
      flipsUnderReadings := [] }





  /- Data-calibrated empirical foundations -/
  , { id := "K.MND.026"
      domain := .mindLanguageAndAI
      title := "Registered Bodien et al. (2024) clinical bounds establish a >24% covert-consciousness miss rate under motor denial"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.bodien2024_behavioral_denial_false_negative_floor
      dependsOn := ["K.MND.014"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role :=
              "Supplies the registered NEJM 2024 proportions 60/241 (CMD among behaviorally unresponsive patients), 43/112 (task response among overtly responsive patients), and 36/60 (dual fMRI+EEG share) directly read by the Lean theorem."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Reading SRC.EMPX.BODIEN.CMD.2024 directly yields cmdRate = 60/241 > 24/100, cmdRate < respRate = 43/112, 1 - respRate = 69/112 > 1/2, and dualShare = 36/60 = 3/5."
      boundaryNote :=
        "Verified directly against DDF.Sources.EmpiricalExtended. Shows both that bedside motor unresponsiveness misses nearly one quarter of covertly conscious severe brain-injury patients and that single-modality neuroimaging itself retains a >50% false-negative rate on overtly responsive patients."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MND.027"
      domain := .mindLanguageAndAI
      title := "Registered Cogitate (2025) cohort bounds verify exact three-modality partitioning and 2/2 rival theory challenges"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.cogitate2025_dual_theory_challenge_verified
      dependsOn := ["K.MND.014"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025"
            readingIds := ["R.EMPX.COGITATE.NO_SINGLE_THEORY_VICTORY"]
            role :=
              "Supplies the registered Nature 2025 cohort counts (256 total = 120 fMRI + 102 MEG + 34 iEEG) and 2/2 theory-challenge tally directly read by the Lean theorem."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Reading SRC.EMPX.COGITATE.CONSCIOUSNESS.2025 directly verifies nTotal = 256, fmri + meg + ieeg = 120/256 + 102/256 + 34/256 = 1, weighted participant sum = 256, and theories_substantively_challenged_share = 2/2 = 1."
      boundaryNote :=
        "Certifies the preregistered adversarial dataset showing neither GNWT nor IIT survived core pre-registered predictions unscathed, leaving reductive functional correlates of consciousness empirically unsettled."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MND.028"
      domain := .mindLanguageAndAI
      title := "Registered Betley, Hubinger, and Farquhar bounds quantify emergent misalignment, sleeper persistence, and semantic-entropy limits"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.ai_emergent_misalignment_and_sleeper_persistence_bound
      dependsOn := ["K.MND.022"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.BETLEY.MISALIGNMENT.2026"
            readingIds := ["R.EMPX.BETLEY.NARROW_TO_BROAD_MISALIGNMENT"]
            role :=
              "Supplies the registered Nature 2026 broad-misalignment rates (20/100 insecure fine-tune vs 0 controls, peak ceiling 50/100) read directly by the theorem."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.HUBINGER.SLEEPER.2024"
            readingIds :=
              ["R.EMPX.HUBINGER.BEHAVIORAL_SAFETY_INSUFFICIENT",
               "R.EMPX.HUBINGER.CONSTRUCTED_PERSISTENCE_SCOPE"]
            role :=
              "Supplies the registered arXiv:2401.05566 prose benchmarks (55/100 vs 15/100 trigger gap; 99/100 post-adversarial-RL persistence)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
            readingIds := ["R.EMPX.FARQUHAR.SEMANTIC_ENTROPY_BOUND"]
            role :=
              "Supplies the registered Nature 2024 mean AUROC benchmarks (790/1000 semantic entropy vs 698/1000, 691/1000, and 687/1000 baselines)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Betley (2026), Hubinger (2024), and Farquhar (2024) verifies 20/100 broad misalignment against 0 controls (peak 1/2), 2/5 sleeper trigger lift and >9/10 post-adversarial-RL persistence, and semantic entropy AUROC beating all three baselines (+92/1000 over P(True)) while retaining >1/5 residual imperfection gap (21/100)."
      boundaryNote :=
        "Quantifies empirically why behavioral surface checks and single-method uncertainty detectors improve safety yet cannot supply complete assurance by themselves; Hubinger's constructed backdoors prove persistence mechanics rather than spontaneous prevalence."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.INS.039"
      domain := .institutionsAndSafeguarding
      title := "Registered IICSA, Royal Commission, Ferguson, and Lisak bounds prove >10:1 expected-harm odds favoring interim safeguarding"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.safeguarding_iicsa_ferguson_protection_threshold
      dependsOn := ["K.INS.009"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds :=
              ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING",
               "R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"]
            role :=
              "Supplies the registered IICSA Truth Project bounds (47/100 no action on contemporaneous disclosures, 67/100 non-disclosure at the time)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.DISCLOSURE.DELAY"
            readingIds := []
            role :=
              "Supplies the registered Australian Royal Commission bounds (23.9 years mean disclosure delay; 57/100 disclosing only in adulthood)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
            readingIds := ["R.EMPX.FERGUSON.FALSE_REPORT_CEILING"]
            role :=
              "Supplies the registered meta-analytic upper 95% CI ceiling (89/1000) for confirmed false sexual assault reports across k = 7 audit studies."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.LISAK.FALSE.REPORT.2010"
            readingIds := ["R.EMPX.LISAK.CONFIRMED_FALSE_PARTITION"]
            role :=
              "Supplies the exhaustive 10-year forensic disposition partition (8 + 61 + 48 + 19 = 136) separating non-proceeding cases from confirmed false reports."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading IICSA, AU RC, Lisak (2010), and Ferguson & Malouff (2016) verifies 47/100 institutional inaction, >20 yr mean disclosure delay, exact Lisak partition to 1 with <6/100 confirmed false vs >1/2 non-proceeding/insufficient, and even at Ferguson's upper 95% CI ceiling fMax = 89/1000, (1 - fMax)/fMax = 911/89 > 10, forcing fMax * C < (1 - fMax) * H whenever missed-abuse harm H and interim precaution cost C satisfy C < 10 * H."
      boundaryNote :=
        "Converts primary safeguarding base rates into a kernel-checked decision inequality: dismissing contemporaneous disclosures without interim protective separation violates expected-harm minimization whenever interim precaution costs less than ten times the harm of unmitigated abuse, while preserving full due-process adjudication for permanent sanctions."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.PHY.028"
      domain := .physicsAndCosmology
      title := "Registered Planck, DESI DR2, and H0DN bounds prove disjoint 1-sigma Hubble intervals separated by 4.24 km/s/Mpc"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.desi2025_hubble_tension_disjoint_1sigma_intervals
      dependsOn := ["K.PHY.001"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.PLANCK.2018"
            readingIds := ["R.EMP.PLANCK.FINITE_LAMBDA_CDM"]
            role :=
              "Supplies the registered Planck 2018 1-sigma H_0 upper bound (67.90 km/s/Mpc) directly read by the theorem."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.DESI.BAO.2025"
            readingIds :=
              ["R.EMPX.DESI.DYNAMICAL_DARK_ENERGY_SIGNAL",
               "R.EMPX.DESI.SYSTEMATICS_CONSERVATIVE_HOLD"]
            role :=
              "Supplies the registered DESI DR2 + CMB H_0 interval (68.17 +/- 0.28), H0DN local consensus H_0 interval (73.50 +/- 0.81), DESY5 w_0 bound, and DDE sigma span [2.8, 4.2]."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Planck (2018) and DESI DR2 / H0DN (2025-2026) verifies planckHi < desiHi < h0dnLo with strict gap h0dnLo - desiHi = 424/100 km/s/Mpc, DESY5 w_0 upper bound > -1, and DDE preference span strictly between 2 and 5 sigma."
      boundaryNote :=
        "Records both the genuine empirical Hubble-tension gap separating early-universe BAO+CMB and local distance-ladder intervals and the epistemic restraint that current dynamical dark-energy preference ([2.8, 4.2] sigma) stays below a 5-sigma discovery threshold."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.PHY.029"
      domain := .physicsAndCosmology
      title := "Registered Adams (2019) bounds verify calibrated astrophysical habitability intervals and Weinberg's 500/729 prefactor"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.adams2019_calibrated_astrophysical_windows
      dependsOn := ["K.PHY.004"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
            readingIds :=
              ["R.EMPX.ADAMS.CONSTRAINED_HABITABILITY_WINDOW",
               "R.EMPX.ADAMS.MULTIPARAMETER_COMPENSATION"]
            role :=
              "Supplies the registered Physics Reports 2019 bounds on fine-structure constant alpha, primordial amplitude Q, Weinberg collapse prefactor, strong-force window, and Hoyle resonance tolerance."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMPX.ADAMS.FINETUNING.2019 verifies 1/1000 < 1/137 < 1/10 with width 99/1000, primordial fluctuation span upper/lower = 10000 (four decades), Weinberg prefactor = 500/729 < 7/10, nuclear strength window width = 16%, and Hoyle resonance tolerance width = 200 keV."
      boundaryNote :=
        "Replaces informal fine-tuning prose with exact rational windows directly from Adams (2019), noting explicitly that multi-parameter co-variation widens working astrophysical regimes relative to single-parameter perturbations."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.PHY.030"
      domain := .physicsAndCosmology
      title := "Registered Bell (2015) and Kirchmair (2009) lower bounds violate both local and non-contextual hidden-variable ceilings"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.kirchmair2009_bell2015_dual_classical_violation
      dependsOn := ["K.PHY.006"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BELL.2015"
            readingIds :=
              ["R.EMP.BELL.NONLOCAL_CORRELATION",
               "R.EMP.BELL.ONTOLOGY_UNDERDETERMINED"]
            role :=
              "Supplies the registered loophole-free CHSH lower 1-sigma bound (111/50 = 2.22 > 2)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
            readingIds := ["R.EMPX.KIRCHMAIR.CONTEXTUALITY_NO_CLONING"]
            role :=
              "Supplies the registered trapped-ion state-independent Kochen-Specker interval [259/50, 11/2] across 10 quantum states."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMP.BELL.2015 and SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM verifies CHSH lower bound > 2, Kochen-Specker lower bound > 4, Kochen-Specker upper bound < 6, and ksStates = 10."
      boundaryNote :=
        "Certifies empirical exclusion of both local hidden-variable realism and non-contextual hidden-variable realism across state-independent experiments, while leaving competing nonlocal or relational quantum ontologies open."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.BIO.017"
      domain := .biologyAndOrigins
      title := "Registered LTEE, Cambrian CA-ID-TIMS, and Jebel Irhoud bounds verify potentiation asymmetry and >1,500x pre-human depth"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.blount_lenski_potentiation_and_deeptime_horizon
      dependsOn := ["K.BIO.001"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.BLOUNT.LENSKI.2012"
            readingIds := ["R.EMPX.BLOUNT.CONTINGENT_NOVELTY_PATHWAYS"]
            role :=
              "Supplies the registered LTEE Cit+ replay bounds (0 pre-20k vs >=17 post-20k mutants; 1/12 Ara-3 fraction; 2,933 bp duplication)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.CAMBRIAN.2018"
            readingIds := []
            role :=
              "Supplies the registered Linnemann CA-ID-TIMS ash-bed bounds (538.99 Ma, 538.58 Ma, 410 ka turnover window)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.HOMO.SAPIENS.HUBLIN"
            readingIds := []
            role :=
              "Supplies the registered Jebel Irhoud TL upper 1-sigma bound (349 ka) for early Homo sapiens."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Blount/Lenski (2008/2012), Linnemann (2018/2019), and Hublin/Richter (2017) verifies 0 pre-20k vs >=17 post-20k Cit+ replay mutants, 1/12 population fraction, 2933 bp duplication, exact 410 ka ash-bed midpoint transition gap, and Cambrian FAD lower bound exceeding Jebel Irhoud upper bound by strictly more than 1,500x."
      boundaryNote :=
        "Anchors both multi-step historical contingency in experimental evolution and the >1,500-fold geochronological gulf separating Cambrian bilaterian radiation from anatomically modern Homo sapiens."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.BIO.018"
      domain := .biologyAndOrigins
      title := "Registered Rockstrom (2023), IPCC AR6, and Schnell (2026) bounds verify 7/8 ESB exceedance and >=5/8 cephalopod sentience"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.rockstrom2023_schnell2026_stewardship_and_sentience_bounds
      dependsOn := ["K.BIO.011"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
            readingIds := ["R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR"]
            role :=
              "Supplies the registered Nature 2023 ESB exceedance fraction (7/8), climate thresholds (1.0 C just; 1.5 C safe), and IPCC AR6 2011-2020 warming (1.09 C)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.SCHNELL.EFSA.WELFARE"
            readingIds := ["R.EMPX.SCHNELL.PRECAUTIONARY_SENTIENCE_GRADING"]
            role :=
              "Supplies the registered Birch (2021) / Schnell (2026) cephalopod sentience criteria scores (octopus 6/8-7/8, cuttlefish 6/8, squid 5/8) and EFSA 11 kg/m^2 broiler stocking ceiling."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Rockstrom/IPCC and Schnell/EFSA verifies 7/8 Earth system boundaries exceeded, 1.0 C < 1.09 C < 1.5 C warming position relative to just and safe climate thresholds, octopus/cuttlefish/squid sentience scores meeting or exceeding the 5/8 strong-evidence benchmark, and EFSA broiler stocking ceiling = 11 kg/m^2."
      boundaryNote :=
        "Calibrates biophysical stewardship urgency and taxon-graded non-human sentience ethics directly from peer-reviewed Nature, IPCC, Biological Reviews, and EFSA data."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.020"
      domain := .historyAndCanon
      title := "Registered Honore (1968) Synoptic verbatim overlaps strictly discount naive two-witness multiplication via copiedJointLR"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.EmpiricalCalibrationFoundations.honore1968_synoptic_copy_discount_bound
      dependsOn := ["K.MAT.047"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
            readingIds :=
              ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE",
               "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"]
            role :=
              "Supplies the registered word-level Synoptic statistics (94.14% Mk-Mt parallel, 79.33% Mk-Lk parallel, 3760/8630 Mk-Mt and 2891/8630 Mk-Lk Triple Tradition verbatim rates, and 8-15% John overlap) plugged directly into copiedJointLR."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds :=
              ["R.PREM.EPIST.LATENT_COPY_MIX",
               "R.PREM.EPIST.INDEPENDENT_WITNESSES"]
            role :=
              "Supplies the latent copy-dependence model whose strict discount theorem copied_joint_lr_strictly_below_independent is instantiated on Honore's measured verbatim fractions."
            kind := .formalPremise } ]
      formalStatement :=
        "Directly reading SRC.EMPX.HONORE.SYNOPTIC.1968 verifies >9/10 Mark-Matthew and >3/4 Mark-Luke parallel coverage against <1/5 John upper overlap (>60 percentage points separation), and instantiating EpistemicFoundations.copiedJointLR at cMt = 3760/8630 and cLk = 2891/8630 proves copiedJointLR c p q < (p/q)^2 for all 0 < q < p."
      boundaryNote :=
        "Bridges quantitative biblical scholarship directly into formal Bayesian testimony math: Triple Tradition Synoptic parallels cannot be multiplied as independent witnesses, whereas genuinely distinct chains (Pauline paradosis, Johannine tradition, and hostile Roman/Jewish witnesses) provide independent leverage."
      flipsUnderReadings := ["R.PREM.EPIST.INDEPENDENT_WITNESSES"]
      role := .recordCheck }



  /- Applied, Clinical, Economic, Neurocognitive, and Safeguarding Calibration Foundations -/
  , { id := "K.PER.032"
      domain := .personhoodAndRedress
      title := "Registered IPV, sleep-restriction, and CDC YRBS bounds verify conflict harm, sleep impairment, and youth protective buffers"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.household_conflict_sleep_and_youth_protection_bounds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
            readingIds := ["R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT"]
            role :=
              "Supplies registered IPV attachment longitudinal 95% CI [-8/25, -3/25] and van Eldik interparental negativity maladjustment 95% CI [31/200, 183/1000]."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.CROWLEY.WANG.SLEEP.2024"
            readingIds := ["R.EMPX.CROWLEY.SLEEP_FORMATION_FLOOR"]
            role :=
              "Supplies registered Crowley sleep-restriction memory impairment Hedges g lower bound 13/100 and Wang relational-sleep bounds."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.CDC.YRBS.PARENTS.2023"
            readingIds := []
            role :=
              "Supplies registered CDC 2023 YRBS protective aPR spans (< 1) and Surgeon General 2024 parental functional-stress contrast (41/100 vs 1/5)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Noonan/van Eldik (2020), Crowley/Wang (2024-2025), and CDC YRBS / Surgeon General (2024) verifies strictly negative longitudinal IPV-attachment correlation (< 0), strictly positive interparental maladjustment (> 0), positive sleep-restriction memory loss (> 0), strictly protective youth school connectedness (< 1) and parental monitoring (< 1), and parental functional-impairment stress strictly exceeding double non-parents."
      boundaryNote :=
        "Grounds household formation, protective safety, and rest ethics in verified meta-analytic and federal surveillance bounds rather than anecdotal claims."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.PER.033"
      domain := .personhoodAndRedress
      title := "Registered Lally (2010) and Gollwitzer (2006) bounds verify >14x habit-plateau variance and d = 13/20 cue planning gains"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.habit_formation_asymptote_and_implementation_intention_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.LALLY.GOLLWITZER.HABITS"
            readingIds := ["R.EMPX.LALLY.HABIT_GRACE_OVER_STREAKS"]
            role :=
              "Supplies registered Lally automaticity range [18, 66, 254] days (39/96 good-fit) and Gollwitzer pooled Cohen d = 13/20 across k = 94 tests (N = 8,461)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMPX.LALLY.GOLLWITZER.HABITS verifies 18 < 66 < 254 days to 95% automaticity with upper/lower > 14, fewer than half of enrolled volunteers (39/96) achieving a good asymptotic fit, and Gollwitzer if-then implementation intentions achieving pooled d = 13/20 > 1/2."
      boundaryNote :=
        "Refutes rigid uniform streak-duration myths while quantifying concrete situational cue design for durable moral and behavioral formation."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.INS.040"
      domain := .institutionsAndSafeguarding
      title := "Registered Cochrane debriefing, CODES RCT, and AHRQ TIC bounds separate verified iatrogenic harm from insufficient SOE"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.clinical_trauma_rct_iatrogenic_and_soe_bounds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT"
            readingIds := ["R.EMPX.ROSE.COERCED_DEBRIEFING_CONTRAINDICATED"]
            role :=
              "Supplies registered Cochrane 1-year and 13-month PTSD OR lower bounds (> 1) alongside CODES primary seizure-frequency IRR [14/25, 109/100] (p = 18/125)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
            readingIds := ["R.EMPX.NGUYENFENG.TIC_EVIDENCE_HUMILITY"]
            role :=
              "Supplies registered AHRQ 2025 review counts (4,379 screened, 12/12 high risk of bias, 0 domains above insufficient SOE)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Rose/Goldstein and Nguyen-Feng (2025) proves compulsory single-session debriefing raises 1-year/13-month PTSD odds strictly above 1, CODES primary seizure frequency straddles 1 (p > 1/20), and all 12 included AHRQ TIC studies carried high risk of bias with 0 domains above insufficient strength of evidence."
      boundaryNote :=
        "Enforces clinical humility: prohibits coerced debriefing practices while distinguishing organizational compassion frameworks from RCT-proven clinical efficacy."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.021"
      domain := .historyAndCanon
      title := "Registered Rees (1971) clinical cohort verifies post-bereavement hallucination hierarchy and >70% nondisclosure"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.rees1971_bereavement_hallucination_baseline_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.REES.WIDOWHOOD.1971"
            readingIds := ["R.EMPX.REES.WIDOWHOOD_NONPATHOLOGICAL_BASELINE"]
            role :=
              "Supplies registered exact Rees Table IV proportions across N = 293 interviewed widowed adults (137/293 any, 115/293 presence, 41/293 visual, 39/293 auditory, 34/293 speaking, 8/293 tactile, 723/1000 nondisclosure)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMPX.REES.WIDOWHOOD.1971 verifies > 46/100 overall post-bereavement hallucinatory/presence prevalence, strict modality ordering tactile < speaking < auditory < visual < presence < any, tactile prevalence strictly below 3/100, and prior nondisclosure exceeding 7/10."
      boundaryNote :=
        "Provides an exact clinical baseline for evaluating grief-vision hypotheses in historical resurrection debates without conflating solitary sense-of-presence with group tactile/intersubjective claims."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.INS.041"
      domain := .institutionsAndSafeguarding
      title := "Registered Diamond (2019), Howden-Chapman (2007), and Ostrom (1990/2010) bounds verify housing tradeoffs, RCT gains, and CPR ceilings"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.housing_rentcontrol_insulation_and_ostrom_bounds
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.DIAMOND.RENTCONTROL.2019"
            readingIds := ["R.EMPX.DIAMOND.INCUMBENT_VERSUS_SUPPLY_TRADEOFF"]
            role :=
              "Supplies published AER 2019 San Francisco mobility reduction (1/5) paired with supply contraction (3/20)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007"
            readingIds := ["R.EMPX.HOWDENCHAPMAN.MATERIAL_HOUSING_CAUSAL"]
            role :=
              "Supplies BMJ cluster RCT adjusted OR upper 95% CIs (< 1 across 5 outcomes; 129/100 > 1 for hospital admissions) and 81/100 energy use ratio."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
            readingIds := ["R.EMPX.OSTROM.POLYCENTRIC_MONITORING"]
            role :=
              "Supplies Ostrom Table 5.2 failed-CPR ceiling (<= 3 of 8 principles) and farmer-managed irrigation high-performance rate (18/25 > 7/10)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Diamond (2019), Howden-Chapman (2007), and Ostrom (1990/2010) verifies simultaneous incumbent stability and supply contraction under rent control, upper 95% CI < 1 across five insulation-RCT health/absence endpoints with nonsignificant hospital admissions and 81/100 energy ratio, and Ostrom failed CPR regimes falling strictly below half of the 8 design principles."
      boundaryNote :=
        "Separates causal physical-housing interventions and polycentric governance designs from simplistic economic slogans, strictly excluding working-paper-only estimates absent from published AER 2019."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MND.029"
      domain := .mindLanguageAndAI
      title := "Registered Vosoughi (2018), Guess (2023), and Pennycook (2021) bounds separate misinformation amplification from polarization shift"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.misinformation_diffusion_and_intervention_dissociation_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "Supplies registered Twitter cascade ratios (+7/10 retweets, 6x and 20x spread speed), Facebook no-reshares feed reductions and null polarization CIs, and Twitter accuracy-nudge discernment multiplier (14/5)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMPX.VOSOUGHI.GUESS.MISINFO verifies +7/10 falsehood retweet premium, 1 < 6 < 20 diffusion-time ratios, > 50% political feed reduction under Facebook no-reshares while both affective and issue polarization 95% CIs straddle 0, and > 2x Twitter sharing-discernment gain under accuracy nudges."
      boundaryNote :=
        "Prevents overclaiming short-term platform feed tweaks as belief cures while documenting measurable accuracy-attention improvements."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MND.030"
      domain := .mindLanguageAndAI
      title := "Registered Maoz (2019), Varley (2005), and Schaeffer (2023) bounds verify volition, language-thought, and emergence dissociations"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.volition_language_and_emergence_dissociation_bounds
      dependsOn := ["K.MND.026"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SCHURGER.MAOZ.VOLITION"
            readingIds := ["R.EMPX.VOLITION.DELIBERATE_CHOICE_PRESERVED"]
            role :=
              "Supplies registered Maoz Cz Bayes factors (arbitrary-hard 15369/50 vs deliberate-hard slope 9/100) and participant slope shares (7/9 vs 5/18)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.FEDORENKO.LANGUAGE.2024"
            readingIds := ["R.EMPX.FEDORENKO.THOUGHT_BEYOND_TEXT"]
            role :=
              "Supplies registered Varley agrammatic patient scores (< 1/2 chance on spoken/written reversible syntax vs >= 7/8 subtraction and >= 17/20 division)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
            readingIds := ["R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"]
            role :=
              "Supplies registered Schaeffer BIG-Bench audit (4/39 emergent metrics; >= 23/25 concentrated in two nonlinear/discontinuous metrics)."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Maoz (2019), Varley/Fedorenko (2005/2024), and Schaeffer/Geirhos (2023/2020) proves a > 3,000-fold Bayes-factor gulf separating arbitrary from deliberate readiness slopes, below-chance reversible syntax coexisting with >= 85% hierarchical arithmetic in agrammatic aphasia, and > 92% of claimed BIG-Bench emergence arising under two discontinuous/nonlinear metrics."
      boundaryNote :=
        "Blocks naive Libet-style determinism claims, blocks equating LLM verbal fluency with non-linguistic reasoning, and warns against metric-artifact scaling claims."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.INS.042"
      domain := .institutionsAndSafeguarding
      title := "Registered CIASE (2021) victim lower bounds and Hanson (2005) recidivism and risk-predictor bounds satisfy recorded thresholds"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.ciase2021_hanson2005_safeguarding_replication_bound
      dependsOn := ["K.INS.039"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.CIASE.SAUVE.2021"
            readingIds :=
              ["R.EMPX.CIASE.FOURTH_JURISDICTION_REPLICATION",
               "R.EMPX.CIASE.PROPORTIONAL_INSTITUTIONAL_RISK"]
            role :=
              "Supplies registered INSERM/CIASE 95% CI victim lower bounds (165,000 clergy; 265,000 incl. lay) and general-population Church-sphere prevalence upper bound (< 1/100)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.HANSON.RECIDIVISM.2005"
            readingIds :=
              ["R.EMPX.HANSON.BEHAVIORAL_RISK_OVER_REMORSE",
               "R.EMPX.HANSON.RECIDIVISM_NOT_UNIFORM"]
            role :=
              "Supplies registered 5-6 yr sexual recidivism (137/1000) and any recidivism (362/1000) base rates plus strictly positive 95% CIs for sexual deviancy and antisocial orientation predictors."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading SRC.EMPX.CIASE.SAUVE.2021 and SRC.EMPX.HANSON.RECIDIVISM.2005 verifies clergyLo > 160,000, layLo > 260,000, Church-sphere prevalence upper bound < 1/100, 5-6 yr sexual recidivism > 1/8 and any recidivism > 1/3, and lower 95% CI bounds > 1/5 for sexual deviancy, > 0 for antisocial orientation (sexual), and > 2/5 for antisocial orientation (any violent)."
      boundaryNote :=
        "Record-check verification of registered CIASE (2021) and Hanson & Morton-Bourgon (2005) quantitative intervals. Downstream institutional reinstatement policies require separate decision-theoretic and governance premises beyond these registered statistics."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.PER.034"
      domain := .personhoodAndRedress
      title := "Registered VanderWeele (2016) mortality/suicide dose-response contrasts with Kelly (2024) 2.5x self-report prosociality gap"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.vanderweele2016_communal_practice_vs_kelly2024_selfreport_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016"
            readingIds :=
              ["R.EMPX.VANDERWEELE.COMMUNAL_PARTICIPATION_HEALTH",
               "R.EMPX.VANDERWEELE.OBSERVATIONAL_CONFOUNDING_LIMIT"]
            role :=
              "Supplies registered Nurses' Health Study mortality HRs (67/100 < 37/50 < 87/100 < 1) and suicide HRs (>= 1/wk upper 23/50 < 1/2 vs < 1/wk straddling 1)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := ["R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP"]
            role :=
              "Supplies registered 60-year prosociality meta-analysis ratio self-report / measured behavior = 5/2."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading VanderWeele/Li (2016) and Kelly et al. (2024) proves strict monotone all-cause mortality reduction across attendance tiers with weekly-plus suicide HR upper 95% CI < 1/2 (whereas < 1/wk straddles 1), paired with an exact 5/2 self-report-to-behavior inflation ratio in religious prosociality."
      boundaryNote :=
        "Demonstrates balanced empirical discipline: embodied weekly community correlates with substantial health protection, yet neither proves metaphysical truth nor erases the gap between professed virtue and observed behavior."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MND.031"
      domain := .mindLanguageAndAI
      title := "Registered Parnia AWARE/AWARE-II trials keep cardiac-arrest consciousness open while Lane-Martin and Camerer calibrate complexity and shrinkage"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.AppliedCalibrationFoundations.parnia2023_aware_frontier_and_lane_camerer_bounds
      dependsOn := ["K.MND.026"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.PARNIA.AWARE.2023"
            readingIds :=
              ["R.EMPX.PARNIA.ZERO_VERIFIED_VISUAL_TARGETS",
               "R.EMPX.PARNIA.LUCID_RECALL_UNDER_ISCHEMIA"]
            role :=
              "Supplies registered AWARE 2014 and AWARE-II 2023 outcomes (0 verified visual target hits in both, paired with 46/101 and 11/28 cognitive memories, 3/14 transcendent RED, and 1/28 auditory recall)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.LANE.CAMERER.COMPLEXITY"
            readingIds :=
              ["R.EMPX.LANE.BIOENERGETIC_EUKARYOTE_THRESHOLD",
               "R.EMPX.CAMERER.EFFECT_SIZE_SHRINKAGE_DISCIPLINE"]
            role :=
              "Supplies registered Lane & Martin whole-cell power contrast (0.49 vs 2,286 pW) and Camerer SSRP replication rate (13/21) with 46.2% mean relative effect size."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Directly reading Parnia (2014/2023) and Lane-Martin / Camerer (2010/2018) verifies zero verified visual target hits across both cardiac-arrest studies alongside > 3/8 survivor memory recall and > 1/5 transcendent RED, > 4,600-fold eukaryote-to-prokaryote whole-cell power expansion, and 13/21 social-science replication at < 1/2 original mean relative effect size."
      boundaryNote :=
        "Prevents apologetic overclaiming on NDE visual verification while preserving an honest open consciousness frontier and conservative social-science effect shrinkage."
      flipsUnderReadings := []
      role := .recordCheck }

  /- Cross-Domain Mathematical Bridges & Archaeology/Manuscript/Comparative Witnesses -/
  , { id := "K.MAT.051"
      domain := .mathematicsAndInformation
      title := "Three-witness star copying strictly sandwiches joint likelihood ratios between single-witness p/q and independent (p/q)^3"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.MultiStreamTestimonyAndInformationBridges.starThreeLR_strict_sandwich
      dependsOn := ["K.MAT.047"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := ["R.PREM.EPIST.LATENT_COPY_MIX", "R.PREM.EPIST.INDEPENDENT_WITNESSES"]
            role :=
              "Supplies the star-copying likelihood structure generalizing two-witness copy discounting to three-report stemmata."
            kind := .formalPremise }
        , { sourceId := "SRC.HISC.KETEF.HINNOM"
            readingIds := ["R.HISC.KETEF.PREEXILIC_BLESSING", "R.PHIL.HTQ007.R2", "R.PHIL.HTQ007.R3"]
            role :=
              "The two silver amulets independently attest wording of the priestly blessing. Their evidence is limited to the text preserved on the plaques."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.MESHA.STELE"
            readingIds := ["R.HISC.MESHA.YHWH_OMRI_ANCHOR"]
            role :=
              "Hostile ninth-century BCE Moabite royal inscription exemplifies an independent external witness branch."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.CYRUS.CYLINDER"
            readingIds := ["R.HISC.CYRUS.REPATRIATION_POLICY_FIT", "R.HISC.CYRUS.NO_JUDAH_MENTION"]
            role :=
              "Achaemenid clay cylinder supplies an independent imperial policy corroboration with explicit scope limits."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.GALLIO.DELPHI"
            readingIds := ["R.HISC.GALLIO.PAULINE_CHRONOLOGY_ANCHOR", "R.PHIL.HTQ010.R2"]
            role :=
              "The imperial letter independently dates the proconsulship of Gallio. Acts supplies the account of the hearing involving Paul."
            kind := .textualWitness } ]
      formalStatement :=
        "For any interior copying probabilities 0 < c1, c2 < 1 and diagnostic witness parameters 0 < q < p, the three-report star-copying likelihood ratio strictly satisfies p/q < starThreeLR c1 c2 p q < (p/q)^3."
      boundaryNote :=
        "Proves mathematically that partial copying neither collapses three reports down to a single report (unless c1 = c2 = 1) nor allows naive cubic multiplication (unless c1 = c2 = 0)."
      flipsUnderReadings :=
        [ "R.PREM.EPIST.INDEPENDENT_WITNESSES"
        , "R.PHIL.HTQ007.R2"
        , "R.PHIL.HTQ007.R3"
        , "R.PHIL.HTQ010.R2" ] }

  , { id := "K.HIS.022"
      domain := .historyAndCanon
      title := "Honore (1968) 3-stream Synoptic block strictly discounts cubic multiplication while independent streams amplify posterior odds"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.MultiStreamTestimonyAndInformationBridges.honore_multistream_hierarchical_testimony_bound
      dependsOn := ["K.MAT.051", "K.HIS.020"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
            readingIds := ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"]
            role :=
              "Supplies exact Mark-Matthew (3760/8630) and Mark-Luke (2891/8630) Triple Tradition verbatim fractions plugged into hierarchicalTestimonyLR."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISC.4QDEUTJ.32.8"
            readingIds := ["R.HISC.4QDEUTJ.SONS_OF_GOD_PRIORITY", "R.PHIL.HTQ001.R1"]
            role :=
              "Qumran Deuteronomy witness illustrates stemmatic textual divergence across independent manuscript families."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.4QDEUTQ.32.43"
            readingIds := ["R.HISC.4QDEUTQ.HEBREW_VORLAGE_FOR_HEB1", "R.PHIL.HTQ001.R2"]
            role :=
              "Qumran 4QDeut^q documents Hebrew-Greek textual lineage tracking (distinct from 4QDeut^j scope)."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.P45"
            readingIds := ["R.HISC.P45.STAUROGRAM_VISUAL_DEVOTION"]
            role :=
              "Early third-century Chester Beatty Gospel/Acts codex attests early cross-stream textual preservation."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.PEGERTON2"
            readingIds := ["R.HISC.PEGERTON2.NOMINA_SACRA_SYSTEM_EARLY"]
            role :=
              "Second-century extra-canonical papyrus exemplifies independent circulation of nomina sacra conventions."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.TARGUM.NEOFITI.MEMRA"
            readingIds := ["R.HISC.NEOFITI.ARAMAIC_WORD_MEDIATOR"]
            role :=
              "Aramaic Targumic Memra idiom provides Second-Temple comparative linguistic context."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.CELSUS.CONTRA"
            readingIds := ["R.HISC.CELSUS.HOSTILE_CONCESSION_EVIDENCE", "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION"]
            role :=
              "Second-century hostile pagan critic Celsus provides an independent external witness stream."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.MELITO.PERIPASCHA"
            readingIds := ["R.HISC.MELITO.PRENICENE_CREATOR_LITURGY", "R.PHIL.HTQ012.R2"]
            role :=
              "Pre-Nicene liturgical sermon witnesses second-century high Christological devotion outside canonical Synoptic copying."
            kind := .textualWitness }
        , { sourceId := "SRC.HISC.MARTYRIUM.POLYCARPI"
            readingIds := ["R.HISC.POLYCARP.WORSHIP_BOUNDARY"]
            role :=
              "Early Smyrnaean martyr testimony witnesses distinct liturgical worship boundaries."
            kind := .textualWitness } ]
      formalStatement :=
        "Instantiating starThreeLR at Honore's registered Mark-Matthew (3760/8630) and Mark-Luke (2891/8630) verbatim fractions proves p/q < starThreeLR cMt cLk p q < (p/q)^3 for all 0 < q < p, and multiplying by any nonempty list of independent corroborating streams (> 1) strictly amplifies the joint likelihood ratio."
      boundaryNote :=
        "Formalizes disciplined historical method: discount literary-dependent Synoptic parallels rigorously, then multiply genuinely independent external, epigraphic, Qumran, and hostile streams cleanly."
      flipsUnderReadings := ["R.PHIL.HTQ001.R1", "R.PHIL.HTQ001.R2", "R.PHIL.HTQ012.R2"] }

  , { id := "K.MAT.052"
      domain := .mathematicsAndInformation
      title := "Registered Landauer, Kolmogorov, Kelly, and Farquhar bounds satisfy recorded thresholds with k >= 1 linear and dyadic monotonicity"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.MultiStreamTestimonyAndInformationBridges.information_thermodynamic_proxy_unification
      dependsOn := ["K.MND.027"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.LANDAUER.1961"
            readingIds := []
            role :=
              "Supplies registered thermodynamic erasure floor (693147/1000000 > 69/100 k_B T per bit)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.KOLMOGOROV.1965"
            readingIds := []
            role :=
              "Supplies registered incompressibility floor (1/2 of length-n binary strings incompressible)."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := ["R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP"]
            role :=
              "Supplies exact 5/2 self-report-to-behavior prosociality inflation ratio."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
            readingIds := ["R.EMPX.FARQUHAR.SEMANTIC_ENTROPY_BOUND"]
            role :=
              "Supplies registered semantic-entropy AUROC (790/1000), leaving a > 1/5 residual error gap."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISX.CLEMENT.ALEX.STROM"
            readingIds := ["R.HISX.CLEMENT.ALEX.STROM.PHILOSOPHICAL_PREPARATION"]
            role :=
              "Patristic precedent integrating disciplined rational and mathematical inquiry with theological accountability."
            kind := .thematicParallel } ]
      formalStatement :=
        "Directly reading Landauer (1961), Kolmogorov (1965), Kelly (2024), and Farquhar (2024) verifies landauerLo > 69/100, kolmLo = 1/2, kellySelf / kellyBeh = 5/2, 1 - farSE > 1/5, and for every Nat k >= 1, k * (69/100) < k * landauerLo and (1/2)^k <= 1/2."
      boundaryNote :=
        "Conjoins four registered empirical/information-theoretic record checks with elementary k >= 1 scaling and dyadic-power inequalities. It does not derive a single mathematical theory unifying physics, algorithmic complexity, psychology, and LLM evaluation; each domain retains its own registered scope."
      flipsUnderReadings := []
      role := .recordCheck }



  /- Equalized 21-Worldview Steelman Scorecard Conclusions (Stage 1A & Stage 2B) -/




  /- Original-language meaning extraction and anti-smuggling foundations -/
  , { id := "K.HIS.023"
      domain := .historyAndCanon
      title := "Strict original-language meaning extraction across 32 high-friction canonical passages isolates direct norms, variants, discourse frames, and scope bridges"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.MeaningExtraction.hardTextExtractionBenchmark_strict_audit
      dependsOn := ["K.HIS.019"]
      sourceBindings :=
        [ { sourceId := "SRC.SE1.GEN.9.20-27"
            readingIds := []
            role := "Flawed human speaker in narrated episode; blocked from narrator/divine attribution and direct universal extraction."
            kind := .textualWitness }
        , { sourceId := "SRC.SE1.DEUT.32.8-9"
            readingIds := []
            role := "Major sense-altering manuscript variant between 4QDeut^j/Old Greek and MT; strictly propagates variant sensitivity."
            kind := .textualWitness }
        , { sourceId := "SRC.SE2.JUDG.11.29-40"
            readingIds := []
            role := "Descriptive narrative report with polysemous headword olah; both syntactically uneliminated senses stay live."
            kind := .textualWitness }
        , { sourceId := "SRC.SE3.JOB.4.7-9"
            readingIds := []
            role := "Dramatic foil dialogue spoken by Eliphaz (rebuked in Job 42:7); blocked by speaker and discourse-frame guards."
            kind := .textualWitness }
        , { sourceId := "SRC.SE3.PS.137.1-9"
            readingIds := []
            role := "Exilic lament petition; blocked from auto-promotion to an exceptionless statutory command."
            kind := .textualWitness }
        , { sourceId := "SRC.SE7.JOHN.7.53-8.11"
            readingIds := []
            role := "Disputed late insertion absent from P66, P75, Sinaiticus, and Vaticanus; strictly propagates variant sensitivity."
            kind := .textualWitness }
        , { sourceId := "SRC.SE8.1COR.14.33B-36"
            readingIds := []
            role := "Local congregational instruction with Western transposition variant and three live grammatical/textual hypotheses."
            kind := .textualWitness }
        , { sourceId := "SRC.SE8.1TIM.2.8-15"
            readingIds := []
            role := "Local Ephesian instruction containing hapax legomenon authentein with both uneliminated lexical glosses preserved."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.MIC.6.8"
            readingIds := []
            role := "Positive direct-universal control: direct prophetic imperative with explicit universal creaturely scope."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.1TIM.1.8-11"
            readingIds := ["R.PHIL.HTQ003.R1"]
            role := "Positive direct-universal control: categorical prohibition of slave-traders/kidnappers (andrapodistais) with universal scope."
            kind := .textualWitness } ]
      formalStatement :=
        "Running extractMeaning under strictExtractionPolicy across the 32-passage cross-corpus benchmark yields exactly 3 direct universal norms (Mic 6:8, Matt 22:34-40, 1 Tim 1:8-11), flags all 5 manuscript-variant passages as variantSensitive, blocks all 6 non-direct discourse frames (character speech, dramatic foil, quoted slogans, parable, apocalyptic symbol), blocks all 6 non-authoritative speaker voices, and flags 23 locally scoped clauses as requiring an explicit ScopeLift bridge."
      boundaryNote :=
        "Establishes an auditable, zero-commentary boundary between observable Layer 0-2 grammar/context and downstream Layer-4 interpretive bridges across the canon."
      flipsUnderReadings := ["R.PHIL.HTQ003.R1"]
      role := .recordCheck }

  , { id := "K.MAT.053"
      domain := .mathematicsAndInformation
      title := "Layer 0-2 textual meaning extraction is mathematically invariant under commentator fame, consensus, institutional backing, and framework alignment"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.MeaningExtraction.authority_prestige_invariance
      dependsOn := ["K.HIS.023"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
            readingIds := []
            role := "Grounds observable speech-act classification in clause syntax rather than downstream reception prestige."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
            readingIds := []
            role := "Separates original-language lexical grounding from external commentator overlays."
            kind := .formalPremise } ]
      formalStatement :=
        "For every BridgePolicy, ExtractedClause c, CommentatorMetadata records m1 and m2 (arbitrary historical fame, era, consensus percentage, institutional endorsement, or framework alignment), and arbitrary ExternalOpinion lists ops1 and ops2, extractMeaningAttributed policy ⟨c, m1, ops1⟩ = extractMeaningAttributed policy ⟨c, m2, ops2⟩."
      boundaryNote :=
        "Formally quarantines historical reception opinions and modern commentary (including author preferences) in Layer X so famous opinions can never overwrite raw grammar, lexical ranges, or immediate discourse context."
      flipsUnderReadings := [] }

  , { id := "K.MAT.054"
      domain := .mathematicsAndInformation
      title := "Any universal norm derived beyond strict original-language extraction must declare a nonempty explicit BridgeRule ledger"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.MeaningExtraction.bridge_transparency_conservation
      dependsOn := ["K.MAT.053"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
            readingIds := []
            role := "Separates grammatical illocutionary force from external normative promotion."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
            readingIds := []
            role := "Pairs transparent assumption accounting with independent witness evaluation."
            kind := .formalPremise } ]
      formalStatement :=
        "Whenever extractMeaning strictExtractionPolicy c evaluates extractsUniversalNormDirectly = false while extractMeaning policy c evaluates extractsUniversalNormDirectly = true, the explicit bridge ledger activatedPolicyBridges policy c is provably nonempty."
      boundaryNote :=
        "Proves mathematically that no silent leap (scope lift, genre promotion, descriptive-to-normative jump, or discourse-frame override) can squeeze an extra-textual conclusion through without exposing the exact BridgeRule used."
      flipsUnderReadings := [] }

  , { id := "K.MAT.055"
      domain := .mathematicsAndInformation
      title := "General set-intersection inconsistency lemma: disjoint model sets have empty intersection and require strictly expanding at least one set for joint consistency"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.MeaningExtraction.flat_literal_intersection_exposes_canonical_tensions
      dependsOn := ["K.MAT.054"]
      sourceBindings :=
        [ { sourceId := "SRC.CC.DEUT.23.15-16"
            readingIds := []
            role := "Illustrative canonical example (prohibiting extradition of an escaped slave) motivating set-intersection tension analysis; not encoded inside this general set lemma."
            kind := .thematicParallel }
        , { sourceId := "SRC.SE1.LEV.25.35-46"
            readingIds := []
            role := "Illustrative canonical example (local Israelite foreign-servitude statute) motivating explicit scoping when two constraint sets are disjoint; concrete corpus UNSAT is proved separately in K.MAT.056."
            kind := .thematicParallel } ]
      formalStatement :=
        "For any type Ω and disjoint sets M1, M2 : Set Ω, M1 ∩ M2 = ∅, and for any supersets lift1 ⊇ M1 and lift2 ⊇ M2 with (lift1 ∩ lift2).Nonempty, ¬ (lift1 = M1 ∧ lift2 = M2)."
      boundaryNote :=
        "Pure general set-intersection inconsistency lemma over arbitrary sets M1, M2 : Set Ω. Concrete textual tensions (such as Deut 23:15-16, Lev 25:35-46, and 1 Tim 1:8-11) are encoded and solved separately in ForwardPremiseCompiler (K.MAT.056)."
      flipsUnderReadings := [] }

  , { id := "K.MAT.056"
      domain := .mathematicsAndInformation
      title := "Naive flat-literal extraction across the 26-passage canonical AST corpus is provably unsatisfiable (UNSAT)"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.ForwardPremiseCompiler.flatLiteral_corpus_unsat
      dependsOn := ["K.MAT.055"]
      sourceBindings :=
        [ { sourceId := "SRC.SE3.JOB.4.7-9"
            readingIds := []
            role := "Eliphaz's strict retribution claim collides with Job 42:7, Eccl 9:11-12, and John 9:1-7 when speaker and dramatic-foil framing are ignored."
            kind := .textualWitness }
        , { sourceId := "SRC.SE1.LEV.25.35-46"
            readingIds := []
            role := "Sinai-scoped foreign chattel permission collides with 1 Tim 1:8-11 when covenant scope is ignored under flat literalism."
            kind := .textualWitness } ]
      formalStatement :=
        "For every truth assignment M : SemanticAtom → Bool, M fails to satisfy compileCorpusFormulas .flatLiteral [] canonicalSemanticCorpus, proved via the sound-and-complete finite-model solver."
      boundaryNote :=
        "Proves mathematically that Layer 0-2 speaker, discourse-frame, and scope extraction are not optional interpretive preferences: flat literalism produces zero valid models."
      flipsUnderReadings := [] }

  , { id := "K.MAT.057"
      domain := .mathematicsAndInformation
      title := "Bottom-up finite-model synthesis over 26 encoded original-language clauses derives 8 forced-true, 2 forced-false, 5 active open-hinge, and 1 unconstrained atom"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.ForwardPremiseCompiler.strict_forward_synthesis_exact_discovery
      dependsOn := ["K.MAT.056"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := []
            role := "Drives text-forced creationHasOrigin across both ex nihilo and temporal-construct readings."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.GEN.1.26-28"
            readingIds := []
            role := "Drives text-forced humanImageBearing across royal, relational, and substantive lexical branches."
            kind := .textualWitness }
        , { sourceId := "SRC.SE3.JOB.42.7-17"
            readingIds := []
            role := "Rebukes Eliphaz and pairs with Eccl 9:11-12 and John 9:1-7 to force strictPresentRetribution false."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := []
            role := "Forces bodilyResurrection across all three finality branches while leaving the finality trilemma open."
            kind := .textualWitness } ]
      formalStatement :=
        "Compiling canonicalSemanticCorpus under strictScoped extraction with zero branch narrowing yields a satisfiable constraint system whose exact solver classifies 8 atoms as forcedTrue, 2 as forcedFalse (strictPresentRetribution, permitChattelSlaveryUniversally), 5 as active openHinge (mediatorUncreated, ECT/Conditionalism/Universalism trilemma, divineCouncilNations), and 1 as unconstrained (forbidExtraditingEscapedSlave, whose covenant-local Deut 23:15-16 clause is filtered out)."
      boundaryNote :=
        "Derives the atom classification forward via the sound-and-complete finite-model solver over the explicitly encoded 26-passage Clause ASTs; the propositional encodings, disjunction branches, and statedClaimReach tags are auditable modeling inputs whose sensitivity is audited in K.MAT.067."
      flipsUnderReadings := [] }

  , { id := "K.MAT.058"
      domain := .mathematicsAndInformation
      title := "Automated accuracy audit grades 19 existing formal premise families directly against live original-language solver outputs"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.ForwardPremiseCompiler.existingPremiseAccuracyAudit_verified
      dependsOn := ["K.MAT.057"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := []
            role := "Honestly graded as non-textual extra-textual mathematics rather than a scriptural derivation."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Mechanically graded as textForcedVerified directly from solver output on humanImageBearing."
            kind := .formalPremise } ]
      formalStatement :=
        "Across 19 audited premise families graded mechanically by gradeExistingPremise against strictScoped solver outputs, exactly 7 are textForcedVerified, 5 are textOpenHingeBranchDependent, 1 is requiresExplicitScopeBridge, 4 are extraTextualMathOrEmpirical, and 2 are textRefutedClaim."
      boundaryNote :=
        "Record-table audit verifying the exact 7/5/1/4/2 breakdown across the 19 modeled premise rows against strictScoped solver outputs."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.024"
      domain := .historyAndCanon
      title := "Original-language lexical and manuscript branch choices propagate end-to-end from Clause ASTs through the SAT solver into executable LogicEngine Hinge 3 and Hinge 4 verdicts"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.ForwardPremiseCompiler.end_to_end_text_branch_propagates_to_logic_engine
      dependsOn := ["K.MAT.057", "K.MAT.048"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.JOHN.1.1-18"
            readingIds := []
            role := "Unrestricted panta vs Philonic instrumental dia branches drive Hinge 3 forward into LogicEngine."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := []
            role := "Non-partitive vs partitive prototokos branches pair with John 1; opposing branches trigger UNSAT."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.MATT.25.41-46"
            readingIds := []
            role := "Three lexical branches of kolasis aionios drive Hinge 4 forward into LogicEngine."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.REV.20.10-15"
            readingIds := []
            role := "Unending torment, second-death destruction, and symbolic-restoration branches complete the Hinge 4 forward pipeline."
            kind := .textualWitness } ]
      formalStatement :=
        "Zero branch narrowing yields mediatorUncreated = openHinge, Hinge 3 = tied, and Hinge 4 = undetermined; selecting Greek Creator-Logos branches yields mediatorUncreated = forcedTrue and flips Hinge 3 to creatorFavored; selecting Commissioned-Agent branches yields mediatorUncreated = forcedFalse and flips Hinge 3 to commissionedAgentFavored; conflicting John/Col branches yield UNSAT; and selecting the three Finality lexical branch sets flips Hinge 4 to almostSureReconciliation, voluntaryConditionalCessationPossible, and hardeningBreaksOpenFuture respectively."
      boundaryNote :=
        "Certifies a complete end-to-end map from encoded original Hebrew/Greek Clause ASTs through formal premise synthesis and compileProfileFromReadings directly into executable LogicEngine verdicts."
      flipsUnderReadings := [] }

  , { id := "K.HIS.025"
      domain := .historyAndCanon
      title := "Treebank census table covers all 66 canonical books (39 OT, 27 NT), 31,140 verses, and 444,339 original-language tokens"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.TreebankMorphology.treebank_covers_all_66_canonical_books
      dependsOn := ["K.HIS.023"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := []
            role := "Opening Hebrew WLC 4.20 verse inside the 23,213-verse OT morphological treebank."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.REV.20.10-15"
            readingIds := []
            role := "Closing Koine Greek SBLGNT book inside the 7,927-verse NT morphological treebank."
            kind := .textualWitness } ]
      formalStatement :=
        "bookMorphologyStats contains 66 canonical book records (39 OT, 27 NT) summing to 31,140 verses and 444,339 word tokens (301,837 Hebrew, 4,948 Aramaic, 137,554 Greek)."
      boundaryNote :=
        "Kernel-checked record-table census verification over bookMorphologyStats generated deterministically by tools/ingest_bible_treebanks.py from OSHB WLC 4.20 and MorphGNT SBLGNT; the separate 810-anchor cross-audit is verified in K.HIS.030."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.026"
      domain := .historyAndCanon
      title := "In the 66-book treebank census table, indicative/wayyiqtol verb tokens (66,314) exceed imperatives (5,951) plus prohibitions (3,693) by more than 6x"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.TreebankMorphology.treebank_indicative_strictly_exceeds_imperative
      dependsOn := ["K.HIS.025"]
      sourceBindings :=
        [ { sourceId := "SRC.SE2.JUDG.11.29-40"
            readingIds := []
            role := "Representative narrative wayyiqtol passage illustrating why descriptive verbs must not be conflated with imperatives."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.MIC.6.8"
            readingIds := []
            role := "Contrasting direct prophetic imperative illustrating the smaller normative verb class in the census table."
            kind := .thematicParallel } ]
      formalStatement :=
        "Summing across bookMorphologyStats yields totalInd = 66,314 indicative/wayyiqtol tokens, totalImp = 5,951 imperative tokens, and totalProh = 3,693 prohibition clauses, satisfying totalInd > 6 * (totalImp + totalProh)."
      boundaryNote :=
        "Kernel-checked record-table inequality over the OSHB WLC 4.20 and MorphGNT SBLGNT morphological census table; NT hapax legomena counts for authenteo and andrapodistes are verified separately in K.HIS.029."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.027"
      domain := .historyAndCanon
      title := "Eight major MT / Qumran / LXX / NT quotation divergences strictly require explicit witness-tradition declaration"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Kernel.TemporalCovenant.textualTraditionDivergences_force_witness_declaration
      dependsOn := ["K.HIS.025"]
      sourceBindings :=
        [ { sourceId := "SRC.SE1.DEUT.32.8-9"
            readingIds := []
            role := "4QDeut^j and Old Greek 'sons of God' versus MT 'sons of Israel'."
            kind := .textualWitness }
        , { sourceId := "SRC.SE5.AMOS.9.7-15"
            readingIds := []
            role := "MT 'remnant of Edom' versus LXX and Acts 15:16-17 'remnant of mankind'."
            kind := .textualWitness }
        , { sourceId := "SRC.SE4.ISA.7.14"
            readingIds := []
            role := "MT almah ('young woman') versus LXX and Matt 1:23 parthenos ('virgin')."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.JER.31.31-34"
            readingIds := []
            role := "MT 'though I was a husband' versus LXX and Heb 8:9 'I disregarded them'."
            kind := .textualWitness } ]
      formalStatement :=
        "All 8 tracked MT / Qumran / LXX / NT inter-textual divergences (Deut 32:8-9, Ps 22:16, Ps 40:6 -> Heb 10:5, Isa 7:14 -> Matt 1:23, Isa 53:11, Jer 31:32 -> Heb 8:9, Amos 9:11-12 -> Acts 15:16-17, Hab 2:4 -> Rom 1:17 / Heb 10:38) in textualTraditionDivergences have unique divergenceIds and carry affectsDownstreamSense = true and requiresWitnessDeclaration = true."
      boundaryNote :=
        "Record-table verification over textualTraditionDivergences ensuring downstream arguments referencing divergent MT, Qumran, and Septuagint witnesses flag their witness tradition explicitly."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MAT.059"
      domain := .mathematicsAndInformation
      title := "6-Era temporal-covenantal indexing yields a satisfiable temporal model of canonicalTemporalConstraints"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.TemporalCovenant.era_indexed_temporal_model_sat
      dependsOn := ["K.MAT.056"]
      sourceBindings :=
        [ { sourceId := "SRC.SE1.LEV.25.35-46"
            readingIds := []
            role := "Indexed strictly to Era 2 (Sinai Covenant) rather than flattened into Era 0 or Era 4."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.1TIM.1.8-11"
            readingIds := []
            role := "Indexed to Era 4 (New Covenant) and Era 5, excluding universal chattel slavery from Era 4 onward."
            kind := .textualWitness }
        , { sourceId := "SRC.SE8.HEB.8.6-13"
            readingIds := []
            role := "Explicit canonical transition marking Sinai covenant obsolescence under the New Covenant."
            kind := .textualWitness } ]
      formalStatement :=
        "There exists a temporal EraModel E : CovenantEra -> SemanticAtom -> Bool satisfying every constraint in canonicalTemporalConstraints (witnessed explicitly by witnessEraModel)."
      boundaryNote :=
        "Formally models canonical covenantal progression across six eras without erasing Sinai-era statutes or New-Covenant prohibitions; sibling theorems in TemporalCovenantAndDivergence prove era-collapsed flattening is UNSAT (era_collapsed_flat_model_unsat) and Era 0 invariants persist across all six eras (creational_invariants_persist_across_all_6_eras)."
      flipsUnderReadings := [] }

  , { id := "K.HIS.028"
      domain := .historyAndCanon
      title := "Whole-canon morphological audit table (7 unsupervised scans and 3 targeted lexical audits) passes rule-classifier consistency"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.BlindDiscovery.blindMinedCandidates_verified
      dependsOn := ["K.HIS.026"]
      sourceBindings :=
        [ { sourceId := "SRC.SE5.MAL.1.6-14"
            readingIds := []
            role := "Top interrogative-densest OT book (47.3 questions per 100 verses), anchoring the dialectical speaker-frame guard (BLIND.05)."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.1COR.6.12-20"
            readingIds := []
            role := "Top interrogative-densest NT book (24.3 questions per 100 verses), anchoring quoted-slogan rebuttal filtering (BLIND.05)."
            kind := .textualWitness } ]
      formalStatement :=
        "Across all 10 script-reproducible records in blindMinedCandidates (unique candidateIds), classifyBlindCandidate agrees with every recorded verdict, partitioning into 7 unsupervisedMorphologicalScan and 3 targetedLexicalAudit entries, and by verdict into 1 candidate premise (BLIND.07 reciprocal allelon symmetry), 4 corroborations (BLIND.03, BLIND.08, BLIND.09, BLIND.10), 4 grammatical signals requiring explicit bridges (BLIND.01 pastoral fear polarity, BLIND.02 epistolary 2pl audience number, BLIND.04 passive voice, and BLIND.06 contested Present vs Aorist imperative aspect), and 1 discourse guard (BLIND.05)."
      boundaryNote :=
        "Record-table consistency check over auditable human-chosen channels, thresholds, and boolean modeling flags paired with counts emitted by tools/mine_blind_canon_candidates.py; BLIND.01 records positive 'fear the LORD' reverence counts alongside 'do not fear' prohibitions, and channels 8-10 are targeted lexical audits rather than unsupervised scans."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MAT.060"
      domain := .mathematicsAndInformation
      title := "Treebank count table across 7 unsupervised morphological scans and 3 targeted lexical audits satisfies exact bounds including positive fear-the-LORD polarity"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.BlindDiscovery.blind_discovery_quantitative_bounds
      dependsOn := ["K.HIS.028"]
      sourceBindings :=
        [ { sourceId := "SRC.SE2.JOSH.1.7-9"
            readingIds := []
            role := "Representative OT 'do not fear' prohibition inside the 34-book distribution (135 prohibitions reported alongside 329 OT yare / 130 YHWH co-occurrences and 95 NT phobeomai / 47 phobos)."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.EPH.5.21-6.9"
            readingIds := ["R.PHIL.ECE013.R1"]
            role := "This epistolary passage illustrates the plural imperative count. In the early witnesses that omit a verb in 5:22, that verse contributes no separate imperative."
            kind := .textualWitness } ]
      formalStatement :=
        "Exact arithmetic over the 10-channel corpus count constants verifies 27 + 7 = 34 > 33 books with 135 anti-fear prohibitions strictly below total fear-lemma counts in both testaments (329 OT yare including 130 YHWH co-occurring verses, 14 OT + NT positive imperatives, 14 OT positive 2nd-person commands, 42 yirah; 95 NT phobeomai, 47 phobos), >70% 2pl (319 vs 117) and >70% Present (404 vs 158, >2.5x) NT epistle imperatives, 100 allelon clauses across 21/27 (>75%) NT books, 2/3 < passive share < 1 on dikaioo, phaneroo, and apokalypto, 46 mishpat+tsedaqah and 33 chesed+emet verses, 39 shama and 38 shuv OT books, and 1,392 combined Channel 10 occurrences."
      boundaryNote :=
        "Kernel-checked record-table arithmetic over script-reproducible OSHB WLC 4.20 and MorphGNT SBLGNT counts (7 unsupervised scans + 3 targeted lexical audits); explicitly reports positive 'fear the LORD' reverence counts beside 'do not fear' prohibitions and keeps Present-vs-Aorist aspectual semantics bounded as an open linguistic bridge."
      flipsUnderReadings := ["R.PHIL.ECE013.R1"]
      role := .recordCheck }

  , { id := "K.MAT.061"
      domain := .mathematicsAndInformation
      title := "General Bayesian coercion-channel theorem: positive coercion strictly shrinks voluntary-assent separation and collapses LR to 1 at full coercion"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.fear_coercion_destroys_voluntary_assent_information
      dependsOn := ["K.MAT.060"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := []
            role := "Bayesian signal channel formalism measuring evidential separation between voluntary and non-voluntary states."
            kind := .formalPremise }
        , { sourceId := "SRC.SE2.JOSH.1.7-9"
            readingIds := []
            role := "Illustrative OT pastoral reassurance parallel; applying the Bayesian coercion theorem to textual ethics requires an explicit normative bridge."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.CR.1JOHN.4.7-21"
            readingIds := []
            role := "Illustrative NT contrast between mature love and fear-driven compliance; not itself a formal hypothesis of the Bayesian channel theorem."
            kind := .thematicParallel } ]
      formalStatement :=
        "For any rational voluntary assent rates pC < pL and positive coercion intensity τ > 0 under coercedRate τ p = (1 - τ) * p + τ, full coercion (τ = 1) forces coercedRate 1 pL = 1, coercedRate 1 pC = 1, and likelihood ratio 1 (0 diagnostic bits), while any τ > 0 strictly shrinks behavioral separation: coercedRate τ pL - coercedRate τ pC < pL - pC."
      boundaryNote :=
        "General Bayesian coercion-channel theorem standing independently of scripture. Biblical 'do not fear' prohibitions (BLIND.01) are predominantly pastoral reassurance to frightened people and coexist with positive 'fear the LORD' reverence commands, so connecting this theorem to biblical anti-coercion ethics requires an explicit normative bridge."
      flipsUnderReadings := [] }

  , { id := "K.MAT.062"
      domain := .mathematicsAndInformation
      title := "Correlated plural oversight strictly lowers capture risk below single-agent capture if and only if shared-failure correlation c < 1"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.correlated_capture_strictly_below_single_iff
      dependsOn := ["K.MAT.060"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := []
            role := "Anti-capture safeguarding requirement isolating why shared-failure independence (c < 1) rather than headcount alone governs plural oversight."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.EPH.5.21-6.9"
            readingIds := []
            role := "Illustrative 2nd-person plural communal NT epistle motivating the analysis of plural accountability."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.6.1-7"
            readingIds := []
            role := "Illustrative early community distribution of oversight across seven representatives to protect overlooked widows."
            kind := .thematicParallel } ]
      formalStatement :=
        "Under correlatedCaptureRisk c p k = c * p + (1 - c) * p^k with 0 <= c <= 1, 0 < p < 1, and k >= 2 members, plural oversight strictly lowers capture risk below single-agent capture (c * p + (1 - c) * p^k < p) if and only if shared-failure correlation satisfies c < 1."
      boundaryNote :=
        "Replaces naive independent-oversight assumptions with a latent-correlation model consistent with copy-dependence: at c = 1 (full groupthink or a shared single point of failure), adding plural members gives zero capture-risk reduction (correlatedCaptureRisk 1 p k = p), whereas any c < 1 yields strict monotonic reduction as k grows."
      flipsUnderReadings := [] }

  , { id := "K.MAT.063"
      domain := .mathematicsAndInformation
      title := "Zero-leverage vulnerable parties face total expropriation under pure bargaining optimization unless an inviolable floor f > 0 is enforced"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.orphan_widow_zero_leverage_expropriated_without_floor
      dependsOn := ["K.MAT.060"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Non-fungible inviolable bearer floor constraint preventing zero-leverage expropriation."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.PS.82.1-8"
            readingIds := ["R.PHIL.ECE004.R1"]
            role := "Illustrative judicial indictment of rulers failing to defend the weak and orphan (BLIND.03 PMI = 8.26)."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.CR.JAS.1.26-27"
            readingIds := []
            role := "Illustrative practical test of authentic religion measured by care for orphans and widows."
            kind := .thematicParallel } ]
      formalStatement :=
        "Given fixed budget B > 0 split between a leveraged coalition (wC > 0, xC >= 0) and a zero-leverage party (wV = 0, xV >= 0, xC + xV = B), every allocation maximizing wC * xC + 0 * xV uniquely sets xV = 0, whereas enforcing a positive floor 0 < f <= B guarantees feasible allocations with xV >= f > 0."
      boundaryNote :=
        "General cooperative-allocation theorem; linking it to the orphan-and-widow PMI coupling (BLIND.03) models socially unleveraged dependents as wV = 0."
      flipsUnderReadings := ["R.PHIL.ECE004.R1"] }

  , { id := "K.MAT.064"
      domain := .mathematicsAndInformation
      title := "General dynamical systems: sustained per-step input holds a floor >= c while one-off impulse decays strictly below c"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.habitual_present_aspect_sustains_floor_while_one_off_decays
      dependsOn := ["K.MAT.060"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.ROM.12.1-21"
            readingIds := []
            role := "Illustrative NT epistle with frequent Present imperatives (BLIND.06); Koine verbal-aspect mapping remains an external linguistic bridge."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.EPH.5.21-6.9"
            readingIds := []
            role := "Illustrative epistolary formation passage; the dynamical theorem itself is purely mathematical and stands independently of Koine aspect debates."
            kind := .thematicParallel } ]
      formalStatement :=
        "Under retention 0 < α < 1 and constant per-step input c > 0, sustained recursion habitState α c (t + 1) = α * habitState α c t + c (with habitState α c 0 = c) satisfies c <= habitState α c t for all t, while a one-off impulse α^t * c decays strictly below c and strictly below habitState α c t for every t >= 1."
      boundaryNote :=
        "General discrete dynamical-systems theorem standing independently of linguistic debates. Mapping Greek Present vs Aorist imperatives uniformly to continuous vs one-off action (BLIND.06) is contested in modern Koine verbal-aspect scholarship (Porter / Fanning), so connecting this theorem to NT imperative grammar requires an explicit linguistic bridge."
      flipsUnderReadings := [] }

  , { id := "K.MAT.065"
      domain := .mathematicsAndInformation
      title := "Under Kant's external full-duty zero-surplus premise (u t = d t), prior moral debt D is cleared if and only if external contribution satisfies D <= Delta"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.repair_needs_outside_iff
      dependsOn := ["K.MAT.060"]
      sourceBindings :=
        [ { sourceId := "SRC.HISX.KANT.KPV"
            readingIds := []
            role := "Kantian moral duty structure supplying the external philosophical assumption that every future step owes full ongoing duty with zero surplus."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := []
            role := "Formal Kantian autonomy and moral-principal postulate boundary."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.ISA.53.3-12"
            readingIds := []
            role := "Illustrative OT parallel depicting cost-bearing vicarious solidarity."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.2COR.5.18-21"
            readingIds := []
            role := "Illustrative NT parallel pairing reconciliation with external cost-bearing."
            kind := .thematicParallel } ]
      formalStatement :=
        "Given per-period moral output u and ongoing duty d satisfying the explicit external Kantian zero-surplus premise (∀ t, u t = d t), cumulative net surplus selfSurplus u d N = 0 at every finite horizon N, so prior moral debt D is cleared (D - (selfSurplus u d N + Δ) <= 0) if and only if external contribution covers D (D <= Δ)."
      boundaryNote :=
        "Explicitly isolates Kant's Religion zero-surplus premise (∀ t, u t = d t) as an external philosophical assumption rather than an arithmetic tautology. The converse side when capacity exceeds ongoing duty is proved in K.MAT.066."
      flipsUnderReadings := [] }

  , { id := "K.MAT.066"
      domain := .mathematicsAndInformation
      title := "Converse side of Kant's moral-repair hinge: any uniform positive surplus s > 0 above ongoing duty clears arbitrary finite debt D > 0 internally"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.BlindDiscoveryMathBridges.surplus_clears_debt_if_capacity_exceeds_duty
      dependsOn := ["K.MAT.065"]
      sourceBindings :=
        [ { sourceId := "SRC.HISX.KANT.KPV"
            readingIds := []
            role := "Supplies the Kantian moral-duty context whose zero-surplus assumption is negated here to isolate the exact converse boundary."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := []
            role := "Formal moral-principal postulate framework contrasting zero-surplus saturation against uniform supererogatory surplus."
            kind := .formalPremise } ]
      formalStatement :=
        "If an agent can produce a uniform strict positive net surplus s > 0 above ongoing duty at every step (∀ t, d t + s <= u t), then for every finite prior debt D > 0 there exists a finite horizon N > 0 with D <= selfSurplus u d N and zero external contribution (Δ = 0)."
      boundaryNote :=
        "Proves via the Archimedean property on Q that Kant's moral-repair antinomy turns strictly on the external philosophical assumption u t <= d t (K.MAT.065) rather than on arithmetic alone: admitting uniform positive surplus above duty clears any finite debt internally."
      flipsUnderReadings := [] }

  /- Additional treebank record checks, scope-retag sensitivity, One-Reality Bridge, and LogicEngine meta verifications -/
  , { id := "K.HIS.029"
      domain := .historyAndCanon
      title := "Whole-canon lemma table confirms authenteo and andrapodistes are NT hapax legomena alongside wide spread of aionios, apollymi, and pas"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.TreebankMorphology.treebank_confirms_nt_hapax_and_key_lemma_spread
      dependsOn := ["K.HIS.025"]
      sourceBindings :=
        [ { sourceId := "SRC.SE8.1TIM.2.8-15"
            readingIds := []
            role := "Contains the sole NT occurrence of authenteo (1 Tim 2:12), verified as 1 occurrence in 1 book across the 137,554-token MorphGNT SBLGNT census."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.1TIM.1.8-11"
            readingIds := []
            role := "Contains the sole NT occurrence of andrapodistes (1 Tim 1:10), verified as 1 occurrence in 1 book across the Greek NT."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.MATT.25.41-46"
            readingIds := []
            role := "Representative occurrence of aionios inside its 19-book NT distribution."
            kind := .textualWitness } ]
      formalStatement :=
        "In canonLemmaDistributions (24 tracked Hebrew and Greek lemmas from OSHB WLC 4.20 and MorphGNT SBLGNT), authenteo and andrapodistes each record 1 total occurrence in 1 NT book, while aionios spans 19 NT books, apollymi spans 16 NT books, and pas spans all 27 NT books."
      boundaryNote :=
        "Kernel-checked record-table verification over canonLemmaDistributions generated by tools/ingest_bible_treebanks.py; establishes canonical frequency spread without selecting a single lexical gloss."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.HIS.030"
      domain := .historyAndCanon
      title := "Treebank cross-audit table verifies all 810 registered Scripture anchors span 66 books (7,152 verses) with exact 809+1 and 554+255 partitions"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.TreebankMorphology.ddf810_treebank_cross_audit_verified
      dependsOn := ["K.HIS.025"]
      sourceBindings :=
        [ { sourceId := "SRC.SE7.JOHN.7.53-8.11"
            readingIds := []
            role := "The single SBLGNT main-text variant-omitted anchor accounting for the 809 primary-resolved + 1 variant-omitted = 810 partition."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := []
            role := "Opening anchor inside the 809 primary-treebank resolved Scripture records covering 7,152 of 31,140 canonical verses."
            kind := .textualWitness } ]
      formalStatement :=
        "ddf810TreebankCrossAudit records 810 registered Scripture anchors covering 66 canonical books and 7,152 distinct verses out of 31,140 treebank verses, partitioning exactly into 809 primary-treebank resolved + 1 SBLGNT variant-omitted anchor and splitting the 809 resolved anchors into 554 imperative/prohibition-bearing + 255 purely non-imperative anchors."
      boundaryNote :=
        "Kernel-checked record-table verification over the deterministic cross-audit summary emitted by tools/ingest_bible_treebanks.py rather than re-parsing raw XML/TSV files inside Lean."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MAT.067"
      domain := .mathematicsAndInformation
      title := "Scope-retag and literal-addressee sensitivity audit isolates which synthesized atoms survive audience filtering versus depend on statedClaimReach"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.ForwardPremiseCompiler.scope_retag_sensitivity_verified
      dependsOn := ["K.MAT.057"]
      sourceBindings :=
        [ { sourceId := "SRC.CC.ECCL.9.11-12"
            readingIds := ["R.PHIL.HTQ009.R1"]
            role := "Sustains innocentSufferPresently = forcedTrue and strictPresentRetribution = forcedFalse even when Job 42:7-17 and John 9:1-7 are re-tagged to specificEpisode."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.1TIM.1.8-11"
            readingIds := []
            role := "Re-tagging from universalCreaturely to congregationLocal shifts forbidSlaveTradeAndAbduction and permitChattelSlaveryUniversally to unconstrained."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.DEUT.23.15-16"
            readingIds := ["R.PHIL.HTQ002.R1", "R.PHIL.HTQ002.R2"]
            role := "The prohibition on returning a fugitive supplies the clause tested here. Reading it as a duty of extradition would reverse its direction before any change in audience scope."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.MIC.6.8"
            readingIds := []
            role := "Universal literal addressee sustaining universalLoveAndJustice = forcedTrue under strictLiteralAddresseeOnly."
            kind := .textualWitness } ]
      formalStatement :=
        "Re-tagging Job 42:7-17 and John 9:1-7 to specificEpisode preserves innocentSufferPresently = forcedTrue and strictPresentRetribution = forcedFalse; re-tagging Exod 23:1-9 and Ezek 34:1-16 to covenantIsraelLocal shifts impartialWitnessAndLeaderAccountability to unconstrained; re-tagging 1 Tim 1:8-11 to congregationLocal shifts both slavery atoms to unconstrained; re-tagging Deut 23:15-16 to universalCreaturely shifts forbidExtraditingEscapedSlave to forcedTrue; Gen 1:1-3 carries literalAddressee = covenantIsraelLocal with statedClaimReach = universalCreaturely while Eccl 9:11-12 carries literalAddressee = universalCreaturely; strictLiteralAddresseeOnly preserves humanImageBearing, universalLoveAndJustice, and innocentSufferPresently as forcedTrue and strictPresentRetribution as forcedFalse while leaving creationHasOrigin, forbidSlaveTradeAndAbduction, impartialWitnessAndLeaderAccountability, and bodilyResurrection unconstrained; and varying literalAddressee across all six ScopeHorizon tags isolates exact single-tag dependences on Gen 1:1-3 (creationHasOrigin, invariant under strictScoped), Mic 6:8 (universalLoveAndJustice), and Eccl 9:11-12 (both retribution atoms)."
      boundaryNote :=
        "Audits transparently which forward-compiled conclusions remain invariant under literal-audience filtering alone and which depend explicitly on statedClaimReach modeling tags."
      flipsUnderReadings := ["R.PHIL.HTQ002.R1", "R.PHIL.HTQ002.R2", "R.PHIL.HTQ009.R1"] }

  , { id := "K.MAT.068"
      domain := .mathematicsAndInformation
      title := "Strict-scoped textual invariants, the ten-stratum GrandUnifiedRealityModel, and open Hinge 3 and Hinge 4 underdetermination cohere jointly"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.LogosOneRealityBridge.logos_one_reality_joint_coherence
      dependsOn := ["K.MAT.057", "K.WVA.006"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := []
            role := "Drives strict-scoped creationHasOrigin alongside well-founded ontological grounding in GrandUnifiedRealityModel."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.GEN.1.26-28"
            readingIds := []
            role := "Drives strict-scoped humanImageBearing alongside non-fungible bearer redress in GrandUnifiedRealityModel."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := ["R.PHIL.FS005.R1"]
            role := "Drives strict-scoped bodilyResurrection while keeping the Hinge 4 finality trilemma open."
            kind := .textualWitness }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Formal premise anchoring victim continuance across every allowed offender finality state."
            kind := .formalPremise } ]
      formalStatement :=
        "Every assignment satisfying the strict-scoped canonical corpus makes eight invariants true and two claims false. One ten-stratum RealityModel satisfies all 26 formulas under interpretReality, sustains the victim across every offender PersonalState, and exports more entropy along each causal path than the positive local entropy decrease. Clause 3 constructs five distinct RealityModel witnesses extending the same ten-stratum model. Under interpretReality, each witness satisfies all 26 strict-scoped corpus formulas. Two realize the Hinge 3 alternatives mediatorUncreated = true and mediatorUncreated = false. The other three realize the Hinge 4 finalities eternalConsciousTorment, conditionalDestruction, and universalRestoration, respectively."
      boundaryNote :=
        "Establishes forward joint consistency between strict-scoped textual invariants and the ten-stratum mathematical reality model while preserving honest underdetermination on Hinge 3 and Hinge 4."
      flipsUnderReadings := ["R.PHIL.FS005.R1"] }

  , { id := "K.MAT.069"
      domain := .mathematicsAndInformation
      title := "Observed mathematical and empirical structure yields six inverse eliminations constraining coherent models of divinity and authority"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.LogosOneRealityBridge.reality_to_divinity_inverse_eliminations
      dependsOn := ["K.WVA.005", "K.MAT.061", "K.FIN.001", "K.INS.007", "K.MAT.062", "K.HNG.024"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds := []
            role := "Anchors the modal-collapse elimination (L3 excludes L1 and L0 excludes L3)."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Anchors bystander-swap aggregate-sum failure and non-fungible bearer redress."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := []
            role := "Anchors the silentRefusal static-compliance countermodel and correlated-oversight boundary (c < 1)."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
            readingIds := []
            role := "Anchors deep-time selective-prevention likelihood-ratio convergence to 0."
            kind := .formalPremise }
        , { sourceId := "SRC.SE3.JOB.42.7-17"
            readingIds := []
            role := "Illustrative canonical witness paired with strictPresentRetribution = false across all strictScoped corpus models."
            kind := .thematicParallel } ]
      formalStatement :=
        "Proves six formal elimination constraints jointly: (1) modal collapse L3 excludes L1 and L0 excludes L3; (2) positive coercion shrinks voluntary-assent separation and collapses LR to 1 at tau = 1; (3) bystander transfers maximize aggregate welfare while leaving the victim unrepaired, no scalar welfare sum recognizes redress, and split traces prevent warranted personal return; (4) strictPresentRetribution is false in every strictScoped corpus model; (5) static AllTwelve admits silentRefusal failing StrengthenedSuite, and correlated plural oversight beats solo capture iff c < 1; and (6) uniform step-ratio cap c < 1 drives selective-prevention likelihood ratio to 0."
      boundaryNote :=
        "Demonstrates inverse inference from verified mathematics and modeled reality constraints to rule out six incompatible theological or institutional models; applying each formal constraint to empirical reality retains its declared modeling assumptions."
      flipsUnderReadings := [] }

  , { id := "K.MAT.070"
      domain := .mathematicsAndInformation
      title := "Four formal boundary diagnostics isolate where naive alignment fails across moral repair, scope sensitivity, non-fungible no-cloning, and correlated oversight"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Kernel.LogosOneRealityBridge.active_tensions_formal_diagnostics
      dependsOn := ["K.MAT.065", "K.MAT.066", "K.MAT.067", "K.PER.006", "K.MAT.062"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := []
            role := "Anchors the two-sided Kantian moral-repair hinge (zero-surplus iff vs positive-surplus clearance)."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Anchors the Hall-matching no-cloning boundary between distinct claims sharing a singleton unit."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := []
            role := "Anchors the correlated-oversight cliff at c = 1 versus strict improvement for c < 1."
            kind := .formalPremise }
        , { sourceId := "SRC.CC.1TIM.1.8-11"
            readingIds := []
            role := "Illustrative passage shifting from forcedTrue to unconstrained under strictLiteralAddresseeOnly."
            kind := .thematicParallel } ]
      formalStatement :=
        "Proves four exact boundary diagnostics: (1) under u t = d t prior debt clears iff D <= Delta, whereas under d t + s <= u t (s > 0) a finite horizon clears any D > 0 internally; (2) strictLiteralAddresseeOnly preserves humanImageBearing, universalLoveAndJustice, and innocentSufferPresently as forcedTrue and strictPresentRetribution as forcedFalse while leaving creationHasOrigin, forbidSlaveTradeAndAbduction, impartialWitnessAndLeaderAccountability, and bodilyResurrection unconstrained; (3) two distinct claimants whose eligible sets both lie inside a singleton {u} have no feasible matching; and (4) correlatedCaptureRisk 1 p k = p while correlatedCaptureRisk c p (k + 1) < correlatedCaptureRisk c p k whenever c < 1."
      boundaryNote :=
        "Surfaces genuine structural tensions and exact flip conditions where naive harmonizations fail, keeping open modeling boundaries explicitly visible."
      flipsUnderReadings := [] }

  , { id := "K.MAT.071"
      domain := .mathematicsAndInformation
      title := "Bidirectional One-Reality Bridge catalog verifies 18 unique entries across all 4 teleology tiers with explicit bridge assumptions"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.LogosOneRealityBridge.one_reality_bridge_catalog_audit
      dependsOn := ["K.MAT.068", "K.MAT.069", "K.MAT.070"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := []
            role := "Representative Tier 4 personal-covenantal anchor represented in oneRealityBridgeCatalog."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := []
            role := "Representative inverse-elimination and active-tension safeguarding anchor in oneRealityBridgeCatalog."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := []
            role := "Representative active-tension moral-repair anchor in oneRealityBridgeCatalog."
            kind := .formalPremise } ]
      formalStatement :=
        "oneRealityBridgeCatalog has length 18 with unique entry IDs, exact 6/6/6 partitioning across forwardDivinityToReality, inverseRealityToDivinity, and activeDiagnosticTension, non-empty coverage of all four TeleologyTier strata, and a non-empty explicit bridgeAssumption string on every entry."
      boundaryNote :=
        "Kernel-checked record-table audit over oneRealityBridgeCatalog ensuring every cross-domain link declares its direction, teleology tier, and explicit modeling bridge."
      flipsUnderReadings := []
      role := .recordCheck }

  , { id := "K.MAT.072"
      domain := .mathematicsAndInformation
      title := "Hinge 3 combines Second Temple likelihood ratios with SBLGNT overlap and a three-bit incarnation penalty"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.hinge3_weighted_mixed_and_copy_discounted
      dependsOn := ["K.MAT.047", "K.MAT.048", "K.MAT.049"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.COL.1.15-20"
            readingIds := ["R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"]
            role := "The two readings assign factors of 13 and 3/13. Selecting both for one passage triggers a conflict."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JOHN.1.1-18"
            readingIds := ["R.GA.JOHN1.CREATOR_LOGOS"]
            role := "The creator reading supplies a second factor of 13 from a different stream than Colossians."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JOHN.5.17-29"
            readingIds := ["R.GA.JOHN5.DIVINE_PREROGATIVE"]
            role := "The transfer reading contributes 13 within the Johannine stream, where the measured overlap is 147/686."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PHIL.2.5-11"
            readingIds := ["R.ER.PHIL2.ADAM_EXALTATION"]
            role := "The exaltation reading contributes 6/13 within the Pauline stream."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.HEB.1.1-4"
            readingIds := ["R.ER.HEB1.APPOINTED_EXALTED_HEIR"]
            role := "The appointed-heir reading contributes 6/13 from the Hebrews stream."
            kind := .textualWitness }
        , { sourceId := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
            readingIds := ["R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.CULT_DISTINCTION", "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.VENERATION_CONTINUITY"]
            role := "Counts of features in twelve mediator records supply the smoothed class likelihoods. Counting broader forms of veneration changes the cult comparison."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.COMPARABLE_WORDING", "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.DIRECTION_OPEN"]
            role := "Within-stream content-bigram overlap sets the common-source rate for each modeled tradition."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROLLED_COMPARISON", "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROL_SENSITIVITY"]
            role := "The controlled four-gram excess sets the default rate across streams. The five-gram excess and raw content-bigram mean supply sensitivity checks."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
            readingIds := ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
            role := "The explicit prerogative premise supplies the narrow creator-class factor of 13."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := ["R.PREM.H3.INCARNATION_PENALTY_BITS"]
            role := "Coding an additional formal primitive costs three bits, giving a likelihood threshold of 8."
            kind := .formalPremise } ]
      formalStatement :=
        "The compiler first combines evidence within each stream, then applies the measured four-gram excess across stream totals. Two Johannine readings yield less support than two creator readings split across Colossians and John. The Philippians and Hebrews agent readings reduce the mixed odds, which still favor the creator. The explicit prerogative factor clears the three-bit threshold with posterior odds of 13/8."
      boundaryNote :=
        "These odds condition on the passage classifications, the use of wording overlap as a proxy for dependence, and the specified MDL codebook."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.073"
      domain := .mathematicsAndInformation
      title := "All 10 active empirical bound queries invoked by LogicEngine resolve to registered non-none RationalInterval records in allDeepSources"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.logicEngine_all_13_empirical_bounds_resolve
      dependsOn := ["K.MND.026", "K.INS.039", "K.HIS.020", "K.HNG.040"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := []
            role := "Supplies the IICSA safeguarding bound verified to resolve with a non-none point estimate."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
            readingIds := []
            role := "Supplies 3 Synoptic overlap bounds verified to resolve inside allDeepSources."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := []
            role := "Supplies the covert-consciousness rate verified to resolve inside allDeepSources."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BETLEY.MISALIGNMENT.2026"
            readingIds := []
            role := "Supplies the emergent-misalignment rate verified to resolve inside allDeepSources."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
            readingIds := []
            role := "Supplies the semantic-entropy AUROC bound verified to resolve inside allDeepSources."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "logicEngineEmpiricalBoundQueries has length 10 (Crook 2014 squid survival bounds are retired from scored Hinge 5), every (sourceId, boundLabel) pair resolves via lookupEmpiricalBound to some iv with iv.point.isSome = true (never silently falling back to 0), and every pair matches an actual empirical SourceRecord in DDF.Sources.allDeepSources."
      boundaryNote :=
        "Kernel meta-verification preventing silent zero-fallback regressions whenever LogicEngine reads active quantitative bounds from DDF.Sources. Archived synthetic AI feasibility trials (summary.csv) reached 1.0 accuracy and 0.0 worst-group error under ordinary balanced resampling across all 3 seeds, and the CRM investigator pilot remains proposed-only without participant outcomes."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.MAT.074"
      domain := .mathematicsAndInformation
      title := "Compiling an empty reading list from neutralCalibrationBase leaves all 11 profile-parameterized axes (including Hinges 1, 2, 4, and 5) undetermined and Hinge 3 tied at odds 1"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.neutralCalibrationBase_truly_neutral
      dependsOn := ["K.MAT.048", "K.MAT.050"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := []
            role := "Neutral baseline odds 1 prior to conditioning on selected reading evidence."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
            readingIds := []
            role := "Verifies zero default bit penalty (odds 1, tied) when no Hinge 3 readings are supplied."
            kind := .formalPremise } ]
      formalStatement :=
        "compileProfileFromReadings on an empty reading list from neutralCalibrationBase succeeds (.ok p) and evaluates all 11 profile-parameterized axes (Hinge 1, Hinge 2, Hinge 4, Hinge 5, Safeguarding, Allocation, Ontology Ground, Modal Creation, Personal Identity, Testimony Dependence, and AI Standing) to .undetermined with witnessTheorem = none, evaluates Hinge 3 to .tied with hinge3PosteriorOdds p = 1, and evaluates Signs and Cosmology to .forecastMissing with witnessTheorem = none."
      boundaryNote :=
        "Kernel meta-verification guaranteeing that LogicEngine injects no hidden directional bias before explicit primary-source or formal-premise readings are supplied."
      flipsUnderReadings := []
      isKernelMeta := true
      role := .kernelMeta }

  , { id := "K.HNG.042"
      domain := .governingHinges
      title := "Five evidence bundles clear both MDL thresholds throughout the measured overlap range"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.hinge3_empirical_calibration_master_audit
      dependsOn := ["K.MAT.047", "K.HNG.012"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX"
            readingIds := ["R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.CULT_DISTINCTION", "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.VENERATION_CONTINUITY"]
            role := "Counts of features in twelve mediator records supply the smoothed class likelihoods. Counting broader forms of veneration changes the cult comparison."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.COMPARABLE_WORDING", "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.DIRECTION_OPEN"]
            role := "Within-stream content-bigram overlap sets the common-source rate for each modeled tradition."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROLLED_COMPARISON", "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROL_SENSITIVITY"]
            role := "The controlled four-gram excess sets the default rate across streams. The five-gram excess and raw content-bigram mean supply sensitivity checks."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"
            readingIds := ["R.EMPH.LXX_MT.DIVINE_PREDICATES.PREDICATE_SPECIFICITY", "R.EMPH.LXX_MT.DIVINE_PREDICATES.ADDRESSEE_OPEN"]
            role := "Hebrew creation stems and Greek worship predicates anchor the comparison of predicate specificity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.GALATZER_LEVY.2018"
            readingIds := ["R.EMPH.GALATZER_LEVY.2018.RECOVERY_VARIATION", "R.EMPH.GALATZER_LEVY.2018.RESIDUAL_HARM"]
            role := "Pooled trajectory shares supply the observed cost, diagnostic sighting ratio and unresolved factor."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.STRANG.2013"
            readingIds := ["R.EMPH.STRANG.2013.DIRECTED_REPAIR", "R.EMPH.STRANG.2013.OUTCOME_SCOPE"]
            role := "The midpoint of the UK conferencing benefit-to-cost range supplies the restorative factor."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SAMPSON_LAUB.2003"
            readingIds := ["R.EMPH.SAMPSON_LAUB.2003.DESISTANCE_OVER_TIME", "R.EMPH.SAMPSON_LAUB.2003.PERSISTENCE_AND_SCOPE"]
            role := "The high-rate chronic share supplies the resistance cap on its reported denominator."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.LALLY.2010"
            readingIds := ["R.EMPH.LALLY.2010.GRADUAL_CHANGE", "R.EMPH.LALLY.2010.TRANSFER_LIMIT"]
            role := "The median time to automaticity supplies the hardening horizon."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.HUNTLEY_KOWALEWSKI.2007"
            readingIds := ["R.EMPH.HUNTLEY_KOWALEWSKI.2007.TRACE_CALIBRATION", "R.EMPH.HUNTLEY_KOWALEWSKI.2007.DEEP_TIME_BURDEN"]
            role := "The complement of the reported Silurian predation peak supplies the selective cap."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.BAR_ON.2018"
            readingIds := ["R.EMPH.BAR_ON.2018.TAXON_SCALE", "R.EMPH.BAR_ON.2018.SENTIENCE_AND_TIME"]
            role := "Animal carbon stocks and taxon shares enter the bound inventory as measures of biomass."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "All 197 empirical hinge queries resolve. The eight three-bit codewords are prefix-free with Kraft sum one. Comparing the two-nature specification with three agent specifications gives signed length differences of +3, 0 and -3 bits. All 15 cells from five evidence bundles and three measured cross-stream rates clear likelihood thresholds 8 and 1. Each bundle clears both thresholds for every rational common-source rate from 0 through 1/10. Three raw limitation readings at 1/13 each cancel three creator readings at 13 each, giving odds of one at independence and at all three measured rates."
      boundaryNote :=
        "The continuous-range result fixes the five class codings. Scoring limitation passages as raw evidence gives the cancellation result before applying a description-length penalty."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.HIS.032"
      domain := .historyAndCanon
      title := "Doubling the passage corpus preserves every strict synthesis result"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.ExpandedTextualCorpusSynthesis.expandedCorpus_preserves_strict_synthesis_invariants
      dependsOn := ["K.MAT.057"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.TH.LEV.19.33-36"
            readingIds := ["R.OTTH.LEV.19.33-36.HOLINESS"]
            role := "The command to love the resident stranger contributes to the shared obligation of love and justice."
            kind := .textualWitness }
        , { sourceId := "SRC.SE1.EXOD.21.16"
            readingIds := ["R.SE1.EXOD.21.16.ANTI_TRAFFICKING_BAN"]
            role := "The prohibition on kidnapping constrains the slavery readings."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.1THESS.4.13-18"
            readingIds := ["R.PAUL.1THESS.4.13-18.NO_PRECEDENCE"]
            role := "The promise that the dead rise before the living join them supports bodily resurrection."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.8.6"
            readingIds := ["R.ER.1COR8.SHEMA_INCLUSION", "R.ER.1COR8.SUBORDINATE_AGENT"]
            role := "The rival readings keep the status of the mediator open."
            kind := .textualWitness } ]
      formalStatement :=
        "Adding 26 original-language passages to the original 26 preserves the strict scoped SAT classification of every atom. Eight assertions remain forced true, two remain forced false and five remain open hinges. The sixteenth atom, the ban on extraditing an escaped slave, remains unconstrained."
      boundaryNote :=
        "The classification uses the registered clause encodings, their scope and discourse filters, and an empty list of additional reading commitments."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.HIS.033"
      domain := .historyAndCanon
      title := "Origin, justice and innocent suffering survive removal of each of three original anchors"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.ExpandedTextualCorpusSynthesis.expandedCorpus_eliminates_single_passage_brittleness
      dependsOn := ["K.HIS.032"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds := ["R.OT.GEN.1.1-3.EX_NIHILO", "R.OT.GEN.1.1-3.ORDERING"]
            role := "Both Genesis readings are removed in the origin test."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.MIC.6.8"
            readingIds := ["R.OT.MIC.6.8.REQUIRED_PRACTICE"]
            role := "Removing Micah tests whether the ethical obligation still follows."
            kind := .textualWitness }
        , { sourceId := "SRC.CC.ECCL.9.11-12"
            readingIds := ["R.CC.ECCL9.ANTI_PROSPERITY_EMPIRICAL_REALISM"]
            role := "Removing Ecclesiastes tests the surviving evidence about suffering and retribution."
            kind := .textualWitness }
        , { sourceId := "SRC.SE3.PS.146.3-9"
            readingIds := ["R.SE3.PS.146.CREATOR_SOLIDARITY_WITH_MARGINALIZED"]
            role := "The same hymn identifies the maker of heaven and earth and people suffering oppression."
            kind := .textualWitness }
        , { sourceId := "SRC.SE4.DAN.4.24-34"
            readingIds := ["R.SE4.DAN4.MERCY_TO_OPPRESSED_AND_IMPERIAL_HUMILITY"]
            role := "The royal letter preserves an independent witness to mercy and justice."
            kind := .textualWitness } ]
      formalStatement :=
        "Remove Genesis 1:1-3, Micah 6:8 or Ecclesiastes 9:11-12 individually and recompile the remaining passages. In all six runs, strict scoped and literal-audience filtering force creation to have an origin, the obligation of love and justice to be universal, and innocent suffering to occur. Strict present retribution is forced false."
      boundaryNote :=
        "The deletion test covers these three named anchors individually in the expanded corpus."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.ONT.022"
      domain := .ontologyAndGround
      title := "One ten-stratum base realizes all six mediator and finality combinations"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Kernel.ExpandedTextualCorpusSynthesis.expandedCorpus_realized_by_five_ten_stratum_reality_models
      dependsOn := ["K.MAT.068", "K.HIS.032"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.1COR.8.6"
            readingIds := ["R.ER.1COR8.SHEMA_INCLUSION", "R.ER.1COR8.SUBORDINATE_AGENT"]
            role := "The two readings of the one Lord supply the mediator alternatives."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.2THESS.1.7-10"
            readingIds := ["R.ER.2THESS1.ETERNAL_EXCLUSION", "R.ER.2THESS1.CONDITIONAL_EXTINCTION", "R.ER.2THESS1.AGE_LONG_PURIFICATION"]
            role := "The three readings of enduring ruin supply exclusion, cessation and reconciliation as finality alternatives."
            kind := .textualWitness } ]
      formalStatement :=
        "There is a common ten-stratum base and a family of six RealityModel witnesses. Each combination of a ground or contingent mediator with an excluded, ceased or communion final state satisfies every strict scoped formula compiled from the 52 passages under interpretReality. Each witness also satisfies the original corpus and gives its designated truth values to the four branch atoms."
      boundaryNote :=
        "Each witness realizes one combination on the same underlying base. The corpus leaves the choice among those six combinations open."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.MND.046"
      domain := .mindLanguageAndAI
      title := "A negative bedside channel cannot discharge a bearer-indexed care obligation"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.negative_channel_cannot_discharge_bearer_care
      dependsOn := ["K.MND.038", "K.MND.045", "K.PER.026"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.26-28"
            readingIds := ["R.OT.GEN.1.26-28.SHARED_IMAGE"]
            role := "Grounds bearer-indexed human standing independent of momentary outward output."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role := "Clinical bedside unresponsiveness alongside covert command-following calibrates the negative-readout blind spot."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPP.BODIEN.SUBGROUPS.2024"
            readingIds := ["R.EMPP.BODIEN.MULTIMODAL_SENSITIVITY_GAIN", "R.EMPP.BODIEN.SITE_AND_CONVENIENCE_SELECTION"]
            role := "Multimodal neuroimaging subgroup counts illustrate how an upstream orthogonal channel separates behavioral twins."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any bearer with full standing across every claim, two visit states of that bearer share identical negative bedside prompt responses and retain full standing while differing in latent recall. No downstream readout of the bedside prompt recovers latent recall, whereas an adapted modality separates the two states."
      boundaryNote :=
        "Standing is supplied as an explicit normative hypothesis on the bearer. Adding an adapted modality separates the constructed model pair without guaranteeing detection for every individual clinical patient."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.INS.051"
      domain := .institutionsAndSafeguarding
      title := "A selected short-run mean can improve while fixed-cohort delivery worsens"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.selected_short_run_mean_improves_while_fixed_cohort_worsens
      dependsOn := ["K.BIO.004", "K.INS.017", "K.INS.049", "K.MND.043"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.PS.82.1-8"
            readingIds := ["R.OT.PS.82.1-8.RESCUE"]
            role := "Judges an administration by delivery to weak and displaced members rather than privileged averages."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.1COR.11.17-34"
            readingIds := ["R.PAUL.1COR.11.17-34.TABLE_EQUITY"]
            role := "Locates hungry excluded members inside one shared assembly rather than scoring only those who eat first."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.SNAP.FINKELSTEIN.2019"
            readingIds := ["R.EMP.SNAP.AGGREGATE_ENROLLMENT", "R.EMP.SNAP.BEARER_TARGETED_NEED"]
            role := "Empirical benefit-access evidence illustrates how selection weights shift reported means away from unreached need."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPP.ROEDIGER.KARPICKE.2006"
            readingIds := ["R.EMPP.ROEDIGER.DUAL_HORIZON_INVERSION", "R.EMPP.ROEDIGER.ECOLOGICAL_TRANSFER_SCOPE"]
            role := "Measured short-term versus delayed retention reversals motivate the horizon-crossing schedule."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every positive-mean weighting on a finite cohort, the Robertson-Price shift equals Cov(w, Y) / E[w] and vanishes under uniform weights. On a ten-person law where only one member returns, the selected short-run score rises above the fixed baseline 1/2 while the full-cohort mean sits at 1/10, and the selected schedule crosses strictly below 1/2 past horizon x = 1."
      boundaryNote :=
        "Uniform weights eliminate selection bias while leaving horizon effects independently testable. Access and retention datasets come from separate populations and endpoints."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.PER.040"
      domain := .personhoodAndRedress
      title := "Repeated external support and a single impulse diverge asymptotically while standing persists"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.repeated_external_anchor_vs_single_impulse_divergence
      dependsOn := ["K.MAT.064", "K.MND.037", "K.PER.033", "K.PER.004"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.ROM.12.1-21"
            readingIds := ["R.PAUL.ROM.12.1-21.CIVIL_PROTECTION"]
            role := "Connects ongoing renewal with durable relational practice."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.WP.PROV.22.6"
            readingIds := ["R.OTWP.PROV22.WISDOM_MAXIM_FORMATION"]
            role := "Presents sustained formative habits as a wisdom trajectory rather than a one-time event."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPH.LALLY.2010"
            readingIds := ["R.EMPH.LALLY.2010.GRADUAL_CHANGE", "R.EMPH.LALLY.2010.TRANSFER_LIMIT"]
            role := "Empirical habit-formation timescales calibrate gradual contraction without fixing spiritual outcomes."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any contraction factor a in (0, 1) and positive input b, a path with repeated input b rises strictly to b / (1 - a) while a single-impulse path decays geometrically to zero, so their gap converges to b / (1 - a). Full bearer standing persists along both trajectories under every loss list, whereas an unreset compounding debt trap at rate 1/10 diverges to infinity while a jubilee reset clears to zero by period 7."
      boundaryNote :=
        "Transfer to human or spiritual formation requires naming the concrete practice, response metric, and corrective anchor. A slower trajectory supplies no verdict on a person's standing."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.CHR.015"
      domain := .christologyAndGrace
      title := "Exogenous escape from a closed distortion basin preserves a free two-option response menu"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.exogenous_basin_escape_preserves_free_response_menu
      dependsOn := ["K.MND.039", "K.CHR.010", "K.CHR.011", "K.HNG.021"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.WP.EZEK.36.25-27"
            readingIds := ["R.OTWP.EZEK36.SPIRIT_ENABLED_MORAL_TRANSFORMATION"]
            role := "Describes an external cleansing and enabling gift rather than self-generated escape."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JOHN.6.37-44"
            readingIds := ["R.GA.JOHN6.44.EFFECTUAL_DRAWING", "R.GA.JOHN6.44.ENABLING_GRACE"]
            role := "Registers both effectual drawing and enabling grace readings of divine initiative."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.MORAL.INJURY.LITZ"
            readingIds := []
            role := "Clinical moral-injury persistence supplies a secular comparison for self-sealing distortion basins."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.GALATZER_LEVY.2018"
            readingIds := ["R.EMPH.GALATZER_LEVY.2018.RECOVERY_VARIATION", "R.EMPH.GALATZER_LEVY.2018.RESIDUAL_HARM"]
            role := "Documents heterogeneous trauma trajectories and persistent chronic subgroups."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "No finite sequence of internal controls leaves the distortion trap basin to enter the healthy open-response set, even when an internal address discloses the facts. A single exogenous aid pulse exits the trap into the healthy set and persists there under idle steps while preserving the original menu with both an admissible free assent run and an admissible refusal run, whereas coercive forcing destroys menu openness."
      boundaryNote :=
        "Persistence in the healthy set holds under the specified post-aid controls. The theorem does not decide between effectual-drawing and enabling-grace readings of John 6 or close Hinge 4."
      flipsUnderReadings := ["R.GA.JOHN6.44.EFFECTUAL_DRAWING"]
      role := .substantiveResult }

  , { id := "K.HIS.034"
      domain := .historyAndCanon
      title := "Correlated common-source reports fall strictly below independent thresholds while anchored channels breach the shock floor"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.correlated_common_source_reports_fail_independent_threshold
      dependsOn := ["K.HIS.008", "K.HIS.020", "K.MAT.051", "K.MAT.072", "K.HNG.016"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.LUKE.1.1-4"
            readingIds := ["R.GA.LUKE1.EYEWITNESS_INQUIRY", "R.GA.LUKE1.LITERARY_CREDENTIALS"]
            role := "Distinguishes explicit transmission inquiry from unverified assumptions of witness independence."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.15.3-8"
            readingIds := ["R.ER.1COR15.EARLY_EYEWITNESS_TRADITION", "R.ER.1COR15.VISIONARY_APPEARANCE_MODEL"]
            role := "Supplies a separate early testimonial stream whose dependence parameters remain open to historical audit."
            kind := .textualWitness }
        , { sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
            readingIds := ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"]
            role := "Quantifies shared Synoptic wording as an empirical case of common-source copying."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.COMPARABLE_WORDING", "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.DIRECTION_OPEN"]
            role := "Measures within-stream Greek wording overlap across NT traditions."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
            readingIds := ["R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROLLED_COMPARISON", "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROL_SENSITIVITY"]
            role := "Measures controlled cross-stream Greek overlap against an external LXX baseline."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every common-shock rate q and individual failure rate r in (0, 1), unanchored panels remain strictly above q for all panel sizes k, whereas any positive number m of decoupled anchored channels drives capture risk strictly below q for sufficiently large k and equals r^k when all channels are anchored. For any positive copy rate c in (0, 1) and informative rates 0 < f < t, there is a strict threshold separating the two-report common-source likelihood ratio from the independent two-report ratio."
      boundaryNote :=
        "Mapping textual overlap onto a probabilistic copy parameter requires an explicit historical provenance argument. Literary independence structure alone cannot settle resurrection or Hinge 3."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.FIN.016"
      domain := .identityAndFinality
      title := "Two-clock harm cessation preserves historical truth and an outstanding bearer-specific claim"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.two_clock_harm_cessation_preserves_history_and_bearer_claim
      dependsOn := ["K.PER.036", "K.FIN.005", "K.SUF.013", "K.ONT.020"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.DEUT.24.16"
            readingIds := ["R.OT.DEUT.24.16.PERSONAL_LIABILITY"]
            role := "Indexes moral accountability to the named bearer rather than transferring liability across substitutes."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.1COR.15.35-54"
            readingIds := ["R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY"]
            role := "Poses the continuity requirement that the renewed bearer remains the same historical subject."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.JA.JOHN.11.33-44"
            readingIds := ["R.JA.JOHN11.EMBODIED_OUTRAGE_AT_DEATH"]
            role := "Treats death and loss as genuine rupture rather than an illusory deficit erased by rebranding."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPH.STRANG.2013"
            readingIds := ["R.EMPH.STRANG.2013.DIRECTED_REPAIR", "R.EMPH.STRANG.2013.OUTCOME_SCOPE"]
            role := "Empirical restorative-conference outcomes illustrate victim-directed repair without settling cross-death identity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPH.WADE.2014"
            readingIds := ["R.EMPH.WADE.2014.FORGIVENESS_RESPONSE", "R.EMPH.WADE.2014.VICTIM_AGENCY"]
            role := "Meta-analytic forgiveness findings distinguish psychological relief from victim-authorized redress."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Applying the two-clock restoration witness increments the historical clock and leaves the historical graph intact, preserving the historical occasion of injury while severing the sustaining causal edge and driving the sustaining Laplacian quadratic form from (x true - x false)^2 to zero. The injured bearer continues in the living configuration, any receipt issued to another bearer leaves Hall deficiency strictly positive at 1, an eligible receipt to the injured bearer drops deficiency to zero, and redeemed life remains strictly above unredeemed injury while staying incomparable with uninjured life."
      boundaryNote :=
        "Ending sustaining harm does not settle why permission was justified or certify resurrection delivery for an actual person. Hinges H1, H2, and H4 retain independent premises."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.INS.052"
      domain := .institutionsAndSafeguarding
      title := "Two-sided intake, independent external review, and a sunset eliminate both compliance vacuums"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.two_sided_intake_review_and_sunset_eliminates_both_vacuums
      dependsOn := ["K.INS.001", "K.INS.007", "K.INS.008", "K.INS.009", "K.INS.044", "K.INS.050"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.1TIM.5.19-21"
            readingIds := ["R.ER.1TIM5.CORROBORATED_PUBLIC_ACCOUNTABILITY", "R.ER.1TIM5.GATEKEEPING_MISUSE_WARNING"]
            role := "Separates formal charge adjudication from protective intake so witness rules cannot suppress care."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.LUKE.17.1-4"
            readingIds := ["R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS"]
            role := "Distinguishes personal forgiveness from unconditional restoration of unsafe access."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.PAUL.1TIM.3.1-13"
            readingIds := ["R.PAUL.1TIM.3.1-13.ONGOING_FITNESS"]
            role := "Keeps ongoing office fitness distinct from preliminary protective review deadlines."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING", "R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"]
            role := "Multi-institution inquiry evidence documents the failure of purely internal review routes."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPP.AURC.DISCLOSURE.2017"
            readingIds := ["R.EMPP.AURC.MULTIDECADE_DELAY_FLOOR", "R.EMPP.AURC.SELF_SELECTION_REPRESENTATIVENESS"]
            role := "Multi-decade disclosure delays underscore why intake floors cannot require immediate corroboration."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In any bounded partial order, excluding both bottom (silent refusal) and top (indefinite freeze) requires two-sided constraints, and any interior interval [L, U] with bottom < L <= U < top is nonempty while excluding both extremes. For every positive review deadline, the reference safeguarding protocol simultaneously satisfies timely intake, deadline expiry, timely evidence review, and external referral, whereas dropping intake admits silent refusal, dropping expiry admits permanent freeze, and dropping external referral leaves a countermodel satisfying the other eleven invariants."
      boundaryNote :=
        "Deadlines are explicit policy parameters and office reinstatement remains governed by its own ongoing fitness rules. Formal countermodels diagnose policy rules without adjudicating factual complaints."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.MAT.082"
      domain := .mathematicsAndInformation
      title := "Landauer thermal erasure cost and coercive assent dilution impose independent bounds"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.CrossLayerSpine.TenEnginesCrossStackTheorems.thermal_erasure_floor_and_coercive_assent_decay_distinct_bounds
      dependsOn := ["K.PHY.011", "K.PHY.033", "K.MAT.061", "K.INS.015"]
      sourceBindings :=
        [ { sourceId := "SRC.NT.PAUL.PHLM.8-21"
            readingIds := ["R.PAUL.PHLM.8-21.MANUMISSIVE_APPEAL", "R.PAUL.PHLM.8-21.KINSHIP_WITHIN_STATUS"]
            role := "Contrasts voluntary consent with pressured compliance without attaching physical heat units to the Greek clause."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMP.LANDAUER.1961"
            readingIds := []
            role := "Establishes the thermodynamic erasure lower bound kB * T * ln 2."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.BERUT.2012"
            readingIds := []
            role := "Experimental optical-trap verification calibrates the physical bit-erasure branch."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.CONFORMITY.ASCH"
            readingIds := []
            role := "Social conformity experiments illustrate why pressured public assent dilutes evidential weight."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "The Gibbs variational free-energy gap equals KL(q || p_beta) >= 0, erasing a fair bit requires heat at least kB * T * ln 2 > 0, and for any informative binary report channel with pressure mixing rate tau in (0, 1), posterior belief decays strictly superlinearly toward the prior pi and collapses to pi at tau = 1. For every heat budget meeting the Landauer floor, the product experiment realizes both full unpressured posterior gain (tau = 0) and completely coerced prior collapse (tau = 1)."
      boundaryNote :=
        "Physical erasure heat and evidential posterior odds carry distinct units and vary independently across the product model. Physical dissipation bounds supply no direct posterior weight for miracles or grace."
      flipsUnderReadings := []
      role := .substantiveResult }

  , { id := "K.MAT.083"
      domain := .mathematicsAndInformation
      title := "Multi-study primary-source pools verify 124 live bounds, six replication brackets, and the exact five-stream four-bit crossover"
      verdictKind := .computableThreshold
      leanDeclaration := ``DDF.Kernel.MultiStudyMetaCalibration.multiStudyMetaCalibration_master_verified
      dependsOn := ["K.MAT.081"]
      sourceBindings :=
        [ { sourceId := "SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY"
            readingIds := ["R.EMPM.ETCBC.DSS.QUMRAN_PRIMARY.LEXICAL_NEIGHBORS", "R.EMPM.ETCBC.DSS.QUMRAN_PRIMARY.PRESERVATION"]
            role := "Anchors Qumran word-preservation and divine-predicate neighbor counts in the multi-tradition bracket."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS"
            readingIds := ["R.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS.SHARED_WORDING", "R.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS.LITERARY_DEPENDENCE"]
            role := "Supplies measured Greek cross-corpus overlap rates tested against the five-stream four-bit crossover."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPM.COMPTC.MARK_284_WITNESSES"
            readingIds := ["R.EMPM.COMPTC.MARK_284_WITNESSES.PAIR_AGREEMENT", "R.EMPM.COMPTC.MARK_284_WITNESSES.SITE_SELECTION"]
            role := "Supplies 284-witness Markan manuscript agreement rates across early and majority witnesses."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL"
            readingIds := ["R.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL.COVERT_RESPONSE", "R.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL.TEST_SENSITIVITY"]
            role := "Replicates covert command-following rates across independent neuroimaging cohorts."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026"
            readingIds := ["R.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026.REPLICATION_RESULTS", "R.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026.DEFINITION_SENSITIVITY"]
            role := "Bounds cross-discipline scientific replication sensitivity across 13 scoring definitions."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "All 124 queries across all 48 multi-study primary empirical sources resolve to exact live intervals matching every cached estimate. Six cross-domain empirical brackets hold over trauma and restorative justice, multi-tradition primary corpora, offending persistence and habit formation, deep-time ecology and nociception, multi-probe cosmology and global demography, and safeguarding, CMD, AI faking, and replicability. Five equal sole-creator streams clear the four-bit threshold of 16 if and only if common-source overlap c lies strictly below 123759/162175, which both measured Apostolic Fathers overlap rates clear."
      boundaryNote :=
        "Record-table audit check: each bracket preserves its source population, denominator, and measurement unit without cross-cohort pooling. The five-stream four-bit crossover is a verified threshold check under the specified equal sole-creator weighting."
      flipsUnderReadings := []
      role := .recordCheck }

  ]

set_option maxRecDepth 32768 in
theorem extensionsAndKernelFoundationsConclusions_ids_nodup :
    DDF.Sources.listNoDups (extensionsAndKernelFoundationsConclusions.map ConclusionEntry.id) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem extensionsAndKernelFoundationsConclusions_decls_nodup :
    DDF.Sources.listNoDups (extensionsAndKernelFoundationsConclusions.map ConclusionEntry.leanDeclaration) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem extensionsAndKernelFoundationsConclusions_exact_counts :
    extensionsAndKernelFoundationsConclusions.length = 118 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .ontologyAndGround) = 2 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .mindLanguageAndAI) = 19 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .biologyAndOrigins) = 6 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .physicsAndCosmology) = 4 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .personhoodAndRedress) = 8 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .institutionsAndSafeguarding) = 10 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .historyAndCanon) = 17 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .christologyAndGrace) = 1 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .identityAndFinality) = 4 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .mathematicsAndInformation) = 34 ∧
    extensionsAndKernelFoundationsConclusions.countP (fun e => e.domain == .governingHinges) = 13 := by decide

end DDF.Kernel
