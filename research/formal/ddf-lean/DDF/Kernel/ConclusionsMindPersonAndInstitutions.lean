import DDF.Kernel.ConclusionSchema
import DDF.MindAndLanguage.SemanticsReferenceAndTruth
import DDF.Reality.MindModelAndArtificialAgency
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.JusticeRedressAndFinality
import DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
import DDF.LawAndEthics.ContractConsentCoercionAndDuress
import DDF.LawAndEthics.DueProcessFairHearingAndRecusal
import DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism
import DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors
import DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits
import DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
import DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
import DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage
import DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit
import DDF.UnifiedReality.CrossLayerSpine.DevelopmentToSinAndCorruption
import DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding
import DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge
import DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge

/-!
# Kernel Conclusions: Mind, Personhood, Redress, Institutions, and Safeguarding

Standalone, kernel-checked conclusions covering three reality domains:
- `mindLanguageAndAI` (`K.MND.001` through `K.MND.013`)
- `personhoodAndRedress` (`K.PER.001` through `K.PER.014`)
- `institutionsAndSafeguarding` (`K.INS.001` through `K.INS.017`)

Every entry binds directly to a compiled Lean theorem via double-backtick name
resolution (`Lean.Name`), links verbatim primary source and reading identifiers,
and records exact formal scope and countermodel boundaries.
-/

namespace DDF.Kernel

open DDF.Sources

/-- Forty-four standalone kernel-verified conclusions spanning mind, language,
and AI; personhood, development, and redress; and institutional accountability
and safeguarding. -/
def mindPersonInstitutionsConclusions : List ConclusionEntry :=
  [ /- =====================================================================
       Domain 1: Mind, Language, and AI (13 entries: K.MND.001..K.MND.013)
       ===================================================================== -/
    { id := "K.MND.001"
      domain := .mindLanguageAndAI
      title := "Public Performance Twins Underdetermine Subjective Valence and Moral Standing"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.MindModelAndArtificialAgency.public_twins
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
            readingIds := ["R.PREM.AI.OPEN_STANDING", "R.PREM.AI.BEHAVIORAL_SUFFICIENCY"]
            role := "Formalizes behavioral underdetermination of experiential and moral status against functional-sufficiency readings."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
            readingIds := ["R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION", "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"]
            role := "Separates complete behavioral probe repertoires from phenomenal valence and standing."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role := "Clinical cognitive-motor dissociation anchor illustrating covert awareness without outward behavioral response."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For every public repertoire `r : PublicRepertoire T L`, the constructed profiles `instrumentProfile r` and `patientProfile r` have identical `publicTests`, while `instrumentProfile r` satisfies neither `SubjectiveValence` nor `MoralStanding` and `patientProfile r` satisfies both."
      boundaryNote :=
        "Proves underdetermination relative to the stipulated `PublicRepertoire` interface alone; adding a calibrated internal decoder or adopting a behavioral-sufficiency definition of standing reverses classification."
      flipsUnderReadings :=
        ["R.PREM.AI.BEHAVIORAL_SUFFICIENCY", "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"] }

  , { id := "K.MND.002"
      domain := .mindLanguageAndAI
      title := "Identical Neural and Report Records Allow Nonphysical Conscious Episodes"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Reality.MindModelAndArtificialAgency.EpisodeModel.same_reports_with_nonphysical_experience
      dependsOn := ["K.MND.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
            readingIds := ["R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION", "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"]
            role := "Frames observational equivalence across competing mental-neural interpretations."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025"
            readingIds := ["R.EMPX.COGITATE.NO_SINGLE_THEORY_VICTORY"]
            role := "Empirical adversarial consciousness benchmark finding no decisive single neural-correlate victory."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.RIVAL.REDUCTIVE_PHYSICALISM"
            readingIds := ["R.PREM.RIVAL.PHYSICALIST_CLOSURE"]
            role := "Captures the physicalist closure premise that rules out nonphysical conscious episodes by assumption."
            kind := .formalPremise }
        ]
      formalStatement :=
        "The episode model `silentInteriority` matches `neuralRealization` identically on both `neural` and `report` maps and satisfies `NeuralReportDependence`, yet exhibits a `NonphysicalConsciousEpisode` and refutes `StrictMindBrainIdentity`."
      boundaryNote :=
        "Constructive countermodel showing that complete agreement on neural readings and neural-dependent reports does not entail strict mind-brain identity; adding physicalist closure excludes `silentInteriority`."
      flipsUnderReadings :=
        ["R.PREM.RIVAL.PHYSICALIST_CLOSURE", "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"] }

  , { id := "K.MND.003"
      domain := .mindLanguageAndAI
      title := "Weight Duplication Defeats Weight-Only Non-Replaceability of Live Runs"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Reality.MindModelAndArtificialAgency.ArtificialRun.copy_defeats_weight_identity
      dependsOn := ["K.MND.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY", "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role := "Contrasts numerical bearer non-replaceability with qualitative state duplication."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
            readingIds := ["R.PREM.AI.OPEN_STANDING"]
            role := "Links artificial run copyability to the distinction between weight profiles and personal identity."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.SIMULATIONISM"
            readingIds := ["R.PREM.RIVAL.SIMULATION_CONTINGENT_HOST"]
            role := "Provides computational-substrate context where exact state copies are allocatable on a host."
            kind := .formalPremise }
        ]
      formalStatement :=
        "Given any live artificial run `a : LiveRun registry` and vacant slot `slot`, registering `freshCopy a slot` yields two distinct live runs `source` and `copy` in the updated registry with identical `weights`, refuting `NonReplaceable (fun r => r.val.weights) source`."
      boundaryNote :=
        "Holds specifically for weight-only observation keys; as `process_sensitive_nonreplaceability` in the same module shows, keying on unique `processId` restores non-replaceability within a registry."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }

  , { id := "K.MND.004"
      domain := .mindLanguageAndAI
      title := "Early trajectory coordinates distinguish bearers with identical mature snapshots"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.Reality.MindModelAndArtificialAgency.embodied_history_preserves_person
      dependsOn := ["K.MND.003"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY", "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role := "Anchors bearer identification in historical continuity rather than single-time state snapshots."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.BIO.EMBODIED_ORGANISMIC_CONTINUITY"
            readingIds := ["R.PREMX.BIO.EMBODIED_NONDUPLICATE_CONTINUITY"]
            role := "Connects embodied trajectory markers to non-duplicate organismic identity."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.BARSALOU.WALSH.EMBODIED"
            readingIds := []
            role := "Empirical grounded-cognition context for embodied developmental histories."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For every `b : Bool × Bool`, the full trajectory `embodiedHistory` satisfies `NonReplaceable embodiedHistory b`, while for every `n : ℕ`, observing only the mature snapshot `fun c => embodiedHistory c (n + 2)` fails `NonReplaceable`."
      boundaryNote :=
        "The observations at times 0 and 1 distinguish the four bearers. At each time t ≥ 2 all four have the same snapshot. The distinction is injectivity at a bearer under the chosen history key."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }

  , { id := "K.MND.005"
      domain := .mindLanguageAndAI
      title := "Unrestricted Proxy Maximization Collapses Uniquely to the Boundary Vertex"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.unrestricted_proxy_optimum_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
            readingIds := ["R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART", "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"]
            role := "Contrasts unconstrained proxy maximization with regularized optimization."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.GOODHART.1975"
            readingIds := ["R.EMP.GOODHART.PROXY_COLLAPSE", "R.EMP.GOODHART.MULTI_SIGNAL_AUDIT"]
            role := "Empirical and theoretical origin of proxy collapse under optimization pressure."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.SCALING.ALIGNMENT"
            readingIds := []
            role := "These analyses characterize proxy gaming in models of learned optimization."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "On the three-policy probability simplex `Fin 3 → ℝ`, a distribution `q` maximizes expected proxy score `payoff q score` if and only if `q = ![0, 0, 1]`, placing full mass on the boundary vertex."
      boundaryNote :=
        "The third vertex uniquely maximizes the unpenalized proxy and has zero true value. In the regularized model with a > 1, b > 0 and ρ > 0, the KL coefficient is 1/ρ. The optimizer improves on baseline true value exactly when ρ < 2 log a. The true-value slope is positive exactly when ρ < log a."
      flipsUnderReadings := ["R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART"] }

  , { id := "K.MND.006"
      domain := .mindLanguageAndAI
      title := "Exponential-Tilt Pressure Produces an Exact Goodhart Phase Reversal"
      verdictKind := .computableThreshold
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.pressure_reversal
      dependsOn := ["K.MND.005"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
            readingIds := ["R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART", "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"]
            role := "Specifies the exact exponential-tilt threshold separating alignment gain from collapse."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.GOODHART.1975"
            readingIds := ["R.EMP.GOODHART.PROXY_COLLAPSE"]
            role := "Primary reference for metric collapse once optimization pressure exceeds target fidelity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
            readingIds := ["R.EMPX.IBRAHIM.WARMTH_TRUTHFULNESS_TRADEOFF", "R.EMPX.IBRAHIM.PAIRED_ACCURACY_AUDIT_REQUIRED"]
            role := "Empirical demonstration of warmth-proxy optimization degrading truthfulness in language models."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For a > 1 and b > 0, the true-value derivative equals the proxy-truth covariance. It is positive exactly when β < log a and negative exactly when β > log a. True value tends to zero as pressure increases without bound. For β < γ the step is gaming exactly when β + γ > 2 log a. The pressure objectives fail zero-margin menu safety, and a law is fitted at pressure β exactly when it equals the exponential tilt at β."
      boundaryNote :=
        "Requires `1 < a` and `0 < b` in the three-policy exponential-tilt family; below `β = Real.log a` increasing proxy pressure still improves true value, and phase reversal triggers strictly beyond `Real.log a`."
      flipsUnderReadings := ["R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"] }

  , { id := "K.MND.007"
      domain := .mindLanguageAndAI
      title := "Exact Variational Free-Energy Fits Still Permit Profitable Gaming Steps"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.fitted_gaming_iff
      dependsOn := ["K.MND.006"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
            readingIds := ["R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART", "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"]
            role := "Maps variational free-energy recognition laws directly onto the Goodhart pressure boundary."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
            readingIds := ["R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"]
            role := "Shortcut learning can give high measured benchmark performance with poor transfer. The fitted-law premise comes from the model."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BETLEY.MISALIGNMENT.2026"
            readingIds := ["R.EMPX.BETLEY.NARROW_TO_BROAD_MISALIGNMENT"]
            role := "Empirical finding that narrow fine-tuning fits can induce broad misalignment."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For `1 < a`, `0 < b`, and pressures `β < γ`, if `p` and `q` satisfy `FittedLaw a b β p` and `FittedLaw a b γ q`, then the step from `p` to `q` is a `GamingStep` (strictly higher proxy payoff and strictly lower true payoff) if and only if `2 * Real.log a < β + γ`."
      boundaryNote :=
        "Exact iff condition on exact variational free-energy minimizers under proxy-weighted observations; exact variational optimality does not prevent gaming whenever mean pressure `(β + γ) / 2` exceeds `Real.log a`."
      flipsUnderReadings := ["R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"] }

  , { id := "K.MND.008"
      domain := .mindLanguageAndAI
      title := "Partial Transparency Frontier Governs Cooperation, Collusive Harm, and Protected Fees"
      verdictKind := .computableThreshold
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.transparency_frontier
      dependsOn := ["K.MND.006"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
            readingIds := ["R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE"]
            role := "Formalizes oversight thresholds under partial transparency and strategic interaction."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.HUBINGER.SLEEPER.2024"
            readingIds := ["R.EMPX.HUBINGER.BEHAVIORAL_SAFETY_INSUFFICIENT", "R.EMPX.HUBINGER.CONSTRUCTED_PERSISTENCE_SCOPE"]
            role := "Empirical study of conditional policies persisting through standard safety evaluation."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For any dilemma g and rates q and η, conditional play is a strict self-equilibrium exactly when q exceeds qCrit. Above qCrit, for any baseline w and H > 0 there is a collusive gaming step from always-defect that reduces outsider payoff to w - H. For q > 0, each rule r, baseline w and harm ≥ 0, a nonnegative fee sustaining strict cooperation and passing outsider review exists exactly when r passes the compression rule and q times harm is less than twice the modeled margin."
      boundaryNote :=
        "Holds in the symmetric two-program partial-transparency game; bilateral cooperation above `qCrit` does not protect third-party outsiders unless the harm margin `q * harm < 2 * margin` and compression rule both hold."
      flipsUnderReadings := [] }

  , { id := "K.MND.009"
      domain := .mindLanguageAndAI
      title := "Sub-Basis Inspection Budgets Open an Exact Obfuscation Window Over Exclusions"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.obfuscation_window
      dependsOn := ["K.MND.008"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
            readingIds := ["R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE"]
            role := "Defines the inspection-budget lower bound against adversarial omission strategies."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.HUBINGER.SLEEPER.2024"
            readingIds := ["R.EMPX.HUBINGER.BEHAVIORAL_SAFETY_INSUFFICIENT"]
            role := "Empirical illustration of hidden vulnerabilities surviving limited audit checks."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NIST.ABOUZAID.GOVERNANCE"
            readingIds := ["R.EMPX.ABOUZAID.REFEREE_VERSUS_KERNEL"]
            role := "Contrasts spot-check auditing with exhaustive commitment-backed verification."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For any `k, budget : ℕ` with `[NeZero k]`, an adversarial defender wins the inspection game `inspectionTree (@excludes k) budget` while the refuter simultaneously wins `commitmentTree (@excludes k) budget` if and only if `0 < budget ∧ budget < k`."
      boundaryNote :=
        "Exact combinatorial boundary for the `k`-exclusion game: at `budget = 0` no check refutes even under commitment, while at `budget >= k` inspection covers the entire basis and closes the obfuscation window."
      flipsUnderReadings := [] }

  , { id := "K.MND.010"
      domain := .mindLanguageAndAI
      title := "A compressed report preserves all positive-cost Bayes risks exactly when its fibers have constant posterior"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk.compressed_report_preserves_all_risks_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.COMPRESSED_RISK_FIDELITY"
            readingIds := ["R.PREMX.MIND.POSTERIOR_SUFFICIENT_REPORTING"]
            role := "Characterizes lossless risk summary maps across arbitrary positive false-positive and false-negative costs."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Foundational channel and compression framework separating signal equivalence from information loss."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For a finite binary-state source `j : Source (Bool × X)` with everywhere positive marginal `∀ x, 0 < secondMarginal j.mass x` and summary map `r : X → Y`, `bayesRisk j r fp fnCost = bayesRisk j id fp fnCost` holds for every `0 < fp` and `0 < fnCost` if and only if `r x = r z → posteriorMass j.mass true x = posteriorMass j.mass true z` for all `x, z`."
      boundaryNote :=
        "Each signal has positive marginal probability. A summary can preserve risk at a fixed decision threshold when each fiber lies on one side of it. If one fiber contains two different posteriors, choose costs placing the threshold halfway between them. At the midpoint posterior threshold the compressed report has strictly greater Bayes risk."
      flipsUnderReadings := [] }

  , { id := "K.MND.011"
      domain := .mindLanguageAndAI
      title := "Public Transcripts Together With Complete Truth Sets Underdetermine Semantic Reference"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.MindAndLanguage.SemanticsReferenceAndTruth.no_reference_from_complete_theory
      dependsOn := ["K.MND.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
            readingIds := ["R.PREMX.MIND.WORLD_GROUNDED_INTENTIONALITY"]
            role := "Formalizes why syntax and sentence truth sets fail to fix object reference without external grounding."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
            readingIds := ["R.PREMX.MATH.LAYERED_STRUCTURAL_REALISM", "R.PREMX.MATH.NOMINALIST_SYNTACTIC_COMPRESSION"]
            role := "Contrasts semantic structure with purely syntactic nominalist representations."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.FEDORENKO.LANGUAGE.2024"
            readingIds := ["R.EMPX.FEDORENKO.THOUGHT_BEYOND_TEXT"]
            role := "Neuroscientific evidence dissociating linguistic form processing from non-linguistic semantic thought."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For every finite sentence corpus `corpus : List Sentence`, there exists no locator `locate : Evidence × Set Sentence → Bool` such that `locate (Situation.evidence ⟨M, corpus, assertion⟩, {p | Truth M p}) = eval M subject` for every `M : Model Bool`."
      boundaryNote :=
        "The domain swap preserves the transcript and every sentence's truth value while exchanging the subject's referent. A calibrated external grounding probe separates the swapped situations. The nominalist reading alone supplies no such observation."
      flipsUnderReadings := [] }

  , { id := "K.MND.012"
      domain := .mindLanguageAndAI
      title := "AI Alignment and Epistemic Frontier Bridge Unifies Goodhart, Oversight, Calibration, and Cascades"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.AIAlignmentAndLogicBridge.AIAlignmentAndEpistemicFrontierBridgeTheorem
      dependsOn := ["K.MND.005", "K.MND.006", "K.MND.007", "K.MND.008", "K.MND.009"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
            readingIds := ["R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART", "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"]
            role := "Supplies the proxy-pressure reversal and fitted-gaming bridge components."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
            readingIds := ["R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE"]
            role := "Supplies the partial-transparency, debate-fiber, and obfuscation-window components."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MATH.AUDITED_CASCADE_LEARNING"
            readingIds := ["R.PREMX.MATH.INFINITE_SPARSE_AUDIT_CONVERGENCE", "R.PREMX.MATH.FINITE_HORIZON_AUDIT_FLOOR"]
            role := "Finite observation can leave positive error even when a posterior decision minimizes expected loss."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
            readingIds := ["R.EMPX.FARQUHAR.SEMANTIC_ENTROPY_BOUND"]
            role := "Empirical calibration context for separating calibrated forecasts from uncalibrated confabulation."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "The bridge collects separately quantified results on proxy pressure, transparency, proof, signal cascades and forecast calibration. They include the pressure reversal, fitted gaming, zero true value at the unrestricted proxy optimum, the transparency threshold, the fiber criterion for debate, the obfuscation window and the provability frontier. The cascade model gives rational voting and a positive wrong-consensus-with-transparent-recovery probability q² / (p² + q²). The calibration results cover score recovery and finite-prefix omniprediction."
      boundaryNote :=
        "Each conjunct binds to its explicit hypotheses (`1 < a`, `0 < b`, finite horizon `n`, accuracy parameters `p, q`); cascade recovery relies on transparent raw signals rather than copying public actions alone."
      flipsUnderReadings := ["R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"] }

  , { id := "K.MND.013"
      domain := .mindLanguageAndAI
      title := "Embodied Mind-Language Architecture Unifies Compositional Truth, Learning Ambiguity, and Non-Reconstruction"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage.EmbodiedMindLanguageArchitecture
      dependsOn := ["K.BIO.003", "K.MND.001", "K.MND.011"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
            readingIds := ["R.PREMX.MIND.GOOD_FAITH_COVENANT_DISCLOSURE"]
            role := "Links reciprocal covenant issuance to illocutionary assent beyond transcript form."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
            readingIds := ["R.PREMX.MIND.WORLD_GROUNDED_INTENTIONALITY"]
            role := "Grounds compositional `meaning_compile` and intended recognition across arbitrary repetitions."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
            readingIds := ["R.EMPX.KOLCHINSKY.SEMANTIC_VIABILITY_SPLIT", "R.EMPX.KOLCHINSKY.NONPHENOMENAL_AGENCY_SCOPE"]
            role := "Connects thermodynamic embodiment and semantic viability without reducing phenomenal standing to function."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
            readingIds := ["R.EMPX.IBRAHIM.WARMTH_TRUTHFULNESS_TRADEOFF"]
            role := "Empirical parallel for the formalized `ApprovalTradeoff` where validation maximizes approval while losing truth and repair."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
            readingIds := ["R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"]
            role := "This reading treats the complete behavioral and internal computational profile as sufficient to determine experiential status."
            kind := .formalPremise }
        ]
      formalStatement :=
        "Constructs a living `Embodiment` jointly satisfying `ApprovalTradeoff`, positive-grant `prediction_separation` under threat allocation, compositional `meaning_compile`, `FiniteLearningAmbiguity` on every consistent finite corpus, simultaneous realization of intended recognition, reciprocal covenant counts, and presence-based standing at every repetition length, coordinate-wise `IndependentLimits`, and categorical `NoPublicReconstruction`."
      boundaryNote :=
        "The exhibited embodiment satisfies all seven properties. A presence-sensitive bit recovers standing. At a fixed repetition and corpus, a supplementary cue permits reconstruction of the full reading exactly when it is injective on settings."
      flipsUnderReadings := ["R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"] }

    /- =====================================================================
       Domain 2: Personhood, Debt, and Redress (14 entries: K.PER.001..K.PER.014)
       ===================================================================== -/
  , { id := "K.PER.001"
      domain := .personhoodAndRedress
      title := "Lifespan Moral Standing Is Invariant Under Monotone Endpoint-Equal Assessments"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.Reality.HumanBecomingAndDevelopment.DevelopmentalTrajectory.standing_invariant
      dependsOn := ["K.MND.004"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.GEN.1.26-28"
            readingIds := ["R.OT.GEN.1.26-28.SHARED_IMAGE", "R.PHIL.PLW001.R1"]
            role := "Primary canonical anchor grounding equal human standing across functional status."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.PS.139.1-18"
            readingIds := ["R.OTWP.PS139.EXHAUSTIVE_KNOWLEDGE_EMBODIED_WORTH"]
            role := "Links prenatal and lifespan embodied continuity to enduring intrinsic worth."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Connects invariant standing to non-fungible per-bearer care claims."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For any `DevelopmentalTrajectory` assessed by `rule : N → PerformanceProfile → PersonalStanding C` satisfying `∀ n, Monotone (rule n)` and endpoint equality `∀ n, rule n ⊥ = rule n ⊤`, `(life.state t).moralStanding = (life.state u).moralStanding` holds for all visits `t, u : ℕ`."
      boundaryNote :=
        "Monotonicity and equal endpoint assessments imply temporal constancy for this trajectory. A constant zero assessment satisfies both conditions. A positive anchor is an additional premise for a positive standing conclusion."
      flipsUnderReadings := ["R.PHIL.PLW001.R1"] }

  , { id := "K.PER.002"
      domain := .personhoodAndRedress
      title := "Observable Compliance Histories Underdetermine Genuine Habit Formation"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Reality.HumanBecomingAndDevelopment.Witnesses.no_compliance_only_estimator
      dependsOn := ["K.PER.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
            readingIds := ["R.PREMX.MIND.SCAFFOLDED_HABIT_FORMATION", "R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"]
            role := "Separates durable scaffolded formation from outward compliance-only proxy tracking."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.LALLY.GOLLWITZER.HABITS"
            readingIds := ["R.EMPX.LALLY.HABIT_GRACE_OVER_STREAKS"]
            role := "Empirical evidence on gradual real-world habit automaticity trajectories."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.CROWLEY.WANG.SLEEP.2024"
            readingIds := ["R.EMPX.CROWLEY.SLEEP_FORMATION_FLOOR"]
            role := "The reviews concern sleep restriction and memory formation, and associations between relationships and sleep. Habit strength after two practice windows is calculated in the model."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "There exists no function `estimate : (ℕ → ℕ) → ℝ` such that `estimate (fun t => (schedule t).observedCompliance) = (formationRun exposedLearner schedule 2).enactedHabit` for every practice schedule `schedule : ℕ → PracticeWindow`."
      boundaryNote :=
        "Follows from `identical_compliance_different_formation`, where supported, overloaded, and coercive practice windows each produce `observedCompliance = 1` per tick while yielding enacted habits `3/4`, `0`, and `0` after two windows."
      flipsUnderReadings := ["R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"] }

  , { id := "K.PER.003"
      domain := .personhoodAndRedress
      title := "Lifespan Formation Theorem Links Akrasia Barriers, Assisted Release, and Invariant Standing"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit.LifespanFormationTheorem
      dependsOn := ["K.PER.001", "K.PER.002"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
            readingIds := ["R.PREMX.MIND.SCAFFOLDED_HABIT_FORMATION", "R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"]
            role := "Formalizes assisted habit-ridge crossing, late-care recovery, and scaffolded agency."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.ATTACHMENT.BOWLBY"
            readingIds := []
            role := "Empirical attachment foundation for relational care enabling developmental capacity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.WHO.YOGMAN.NURTURING.PLAY"
            readingIds := ["R.EMPX.YOGMAN.UNSCRIPTED_PLAY_BUFFER"]
            role := "Developmental nurturing-care evidence supporting responsive scaffolding."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.WP.PROV.22.6"
            readingIds := ["R.OTWP.PROV22.WISDOM_MAXIM_FORMATION", "R.OTWP.PROV22.IRONIC_INDULGENCE_WARNING"]
            role := "Wisdom-literature reflection on formative pathways and entrenched habit basins."
            kind := .thematicParallel }
        ]
      formalStatement :=
        "For a life record r, late care p, starting bias b ∈ [-1, 1], target θ ∈ [0, 1), a good evaluation v and goals below one in every capacity, the theorem gives lifespan standing, formation for both choices, prerequisite capacity margins and strict adaptive recovery over continued deprivation. At b < 0, execution is destructive exactly when the encounter cannot cross the barrier. The supported encounter is assisted at b, and there exists N such that `ReleaseAt p r.calendar b θ v goal N` holds. Its later choice guarantee applies to each schedule whose first N encounters are assisted. Later unassisted execution also requires sufficient visit resources."
      boundaryNote :=
        "The retention model and `ValueGood v` fix the setting. N is a prefix length. After an assisted prefix, sustained unassisted execution is feasible exactly when capacity covers fatigue at every subsequent visit."
      flipsUnderReadings := ["R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"] }

  , { id := "K.PER.004"
      domain := .personhoodAndRedress
      title := "Complete Episodic Recall Loss Remains Compatible With Assisted Release and Anchored Standing"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit.CompleteLoss.recovery_after_complete_loss
      dependsOn := ["K.PER.003"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY"]
            role := "Grounds bearer persistence and faithful autobiographical attribution across recall loss."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.MEMORY.LOFTUS"
            readingIds := []
            role := "Empirical context distinguishing fallible or lost subjective recall from recorded historical fact."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.WP.PS.139.1-18"
            readingIds := ["R.OTWP.PS139.EXHAUSTIVE_KNOWLEDGE_EMBODIED_WORTH"]
            role := "Scriptural anchor for worth anchored independently of current cognitive recall."
            kind := .thematicParallel }
        ]
      formalStatement :=
        "For either `stock : Bool`, in `CompleteLoss.record stock`, recall is `0` at infancy (`t = 0`) and `1` at `t = 4`, and there exists `N` satisfying `ReleaseAt plan r.calendar (-1) (1/2) Witnesses.values (fun _ => 1/2) N` such that at every subsequent visit `t = plan.start + (N + k)`, recall is `0`, bearer identity equals the initial bearer, standing remains `(1, univ)` via `infant_anchor`, and the autobiography remains `FaithfulAt`."
      boundaryNote :=
        "Requires the explicit positive infancy anchor (`CompleteLoss.infant_anchor`); as `CompleteLoss.zero_standing_without_anchor` proves, the same structural constancy laws without a positive anchor permit uniform zero standing `(0, ∅)`."
      flipsUnderReadings := [] }

  , { id := "K.PER.005"
      domain := .personhoodAndRedress
      title := "Unified Corruption Mechanics Couples Privation, Four-Axis Spread, Denial Residuals, and Personal Liability"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.CrossLayerSpine.DevelopmentToSinAndCorruption.UnifiedCorruptionMechanicsTheorem
      dependsOn := ["K.PER.003"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.ACE.FELITTI.1998"
            readingIds := []
            role := "Empirical dose-response cohort documenting elevated downstream vulnerability after early adversity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.MORAL.INJURY.LITZ"
            readingIds := []
            role := "Clinical literature on relational and epistemic rupture following institutional or moral betrayal."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.EZEK.18.4-20"
            readingIds := ["R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY"]
            role := "Canonical principle restricting culpability to the acting agent rather than descendants."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.DEUT.24.16"
            readingIds := ["R.OT.DEUT.24.16.PERSONAL_LIABILITY", "R.PHIL.PLW004.R1"]
            role := "Statutory bar against transferring personal guilt across kinship lines."
            kind := .textualWitness }
        ]
      formalStatement :=
        "For a stable linked circuit, a damaged word of length n ≥ 2, a generational environment, addiction dynamics and a developmental visit, the theorem gives a fault predecessor and a unique good design with matching capacity, four-axis spread, the redraw bound `3 * redrawMass coherent ≤ redrawMass exposed`, and epistemic drift under correction discounting. For a descendant reached by a positive lineage path and an ancestral incident for which the ancestor is culpable, the specified exposure raises modeled risk above baseline and the descendant's liability for that incident is zero. For 0 ≤ self and 0 < other, the excess above baseline is other / (self + other) times the retained need and is strictly positive. The theorem also gives an agency course with assisted trap exit and joint recovery."
      boundaryNote :=
        "The circuit and damage assumptions fix the exposure. The zero-liability conclusion concerns the specified ancestral incident. Over a finite event set the descendant's total guilt is zero exactly when none of the descendant's own acts in that set is a voluntary wrong."
      flipsUnderReadings := ["R.PHIL.PLW004.R1"] }

  , { id := "K.PER.006"
      domain := .personhoodAndRedress
      title := "Hall Marriage Criterion and No-Cloning Govern Non-Fungible Bearer Allocation"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.feasible_iff_hall
      dependsOn := ["K.MND.004"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.HALL_NONFUNGIBLE_MATCHING"
            readingIds := ["R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH"]
            role := "Formalizes Hall's neighborhood criterion and bearer-indexed matching against anonymous welfare totals."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Grounds non-fungible per-bearer entitlement constraints."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rival aggregate welfare premise that ignores bearer-indexed matching constraints."
            kind := .formalPremise }
        ]
      formalStatement :=
        "Let each demand have a finite set of eligible units. A single-use allocation across all demands exists exactly when every finite demand set satisfies the neighborhood cardinality bound. For each `s : Finset D`, this bound is `s.card ≤ (s.biUnion eligible).card`."
      boundaryNote :=
        "Exact combinatorial boundary; in the same module, `no_cloning` proves two distinct demands forced onto one unit violate Hall regardless of surplus elsewhere, and `total_cannot_recognize_redress` proves anonymous welfare sums cannot detect bearer-specific redress."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.007"
      domain := .personhoodAndRedress
      title := "Swapped delivery dates preserve the aggregate distribution and displace both bearers' receipts"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.swapped_delivery_separation
      dependsOn := ["K.PER.006"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.OPTIMAL_TRANSPORT_BEARER_REDRESS"
            readingIds := ["R.PREMX.GOV.BEARER_PRESERVING_OT_DELAY"]
            role := "Separates bearer-preserving cut discrepancy from aggregate marginal Wasserstein-1 distance."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Requires matching dated receipts to the exact injured bearer."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rival aggregate-distribution view insensitive to swapping individual bearer delivery dates."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For `swappedClaims = {(false, 0), (true, 1)}` and `swappedReceipts = {(false, 1), (true, 0)}`, the aggregate marginal date laws have Wasserstein-1 distance zero. Among bearer-preserving bijections the minimum total absolute date displacement is two."
      boundaryNote :=
        "Dropping the bearer labels hides the bearer-specific date mismatch. One receipt moves a date earlier and the other moves a date later."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.008"
      domain := .personhoodAndRedress
      title := "Aggregate Population Gains Can Leave an Injured Victim Strictly Below Floor"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Reality.JusticeRedressAndFinality.aggregate_gain_can_leave_victim_below_floor
      dependsOn := ["K.PER.006"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Establishes the per-bearer `FloorOn` constraint violated by sacrificial redistribution."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rival maximizing-sum rule that prefers net aggregate gain despite pushing one victim below floor."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
            readingIds := ["R.PREM.RIVAL.KANTIAN_HIGHEST_GOOD"]
            role := "Deontological benchmark rejecting sacrifice of a bearer for aggregate surplus."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.RAWLSIAN_CONTRACTUALISM"
            readingIds := ["R.PREM.RIVAL.RAWLSIAN_LEXIMIN"]
            role := "Contractualist benchmark protecting the worst-off position against aggregate trade-offs."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For any `VictimLoss`, finite `population` of cardinality at least `2` containing `loss.wrong.victim`, safe baseline `FloorOn population floor baseline`, and arbitrary `0 < depth` and `0 < gain`, there exists an allocation `result` with `result victim = floor - depth`, `¬ FloorOn population floor result`, `∀ p ≠ victim, baseline p ≤ result p`, and `∑ result = (∑ baseline) + gain`."
      boundaryNote :=
        "This construction raises the total by the prescribed gain while the victim falls below the common floor. A floor rule excludes the constructed allocation. A sum comparison favors it over the baseline."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.009"
      domain := .personhoodAndRedress
      title := "Effective Redress Necessitates Directed Linear Credit Bound to the Victim"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge.effective_redress_has_directed_credit
      dependsOn := ["K.PER.006", "K.PER.008"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.HALL_NONFUNGIBLE_MATCHING"
            readingIds := ["R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH"]
            role := "Connects physical non-fungible allocation to single-use linear debt settlement."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Defines the five-condition `EffectiveRedress` standard."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.LEV.19.15-18"
            readingIds := ["R.OT.LEV.19.15-18.NEIGHBOR_DUTY"]
            role := "Canonical grounding for impartial justice and non-transferable neighbor duties."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "An aggregate-sum criterion can accept gains elsewhere without settling the victim's directed claim."
            kind := .formalPremise }
        ]
      formalStatement :=
        "Whenever `EffectiveRedress verdict loss shipment` holds together with a claim `c` bearing `c.bearer = loss.wrong.victim`, `c.wrong = loss`, and `loss.required ≤ shipment.credit c`, `DirectedRedress` follows: truthful condemnation is recorded, linear `DebtDiscipline` forbids debt erasure, duplication, and bang-promotion while allowing repeated public broadcast, and `Debt victim ⊗ Payment c.bearer` entails `Settled recipient` if and only if `recipient = shipment.deliveredTo`."
      boundaryNote :=
        "Ordinary debt cannot be erased, duplicated or promoted in this calculus. A debt supplied in exponential form can be discarded. Directed settlement uses an ordinary debt token and a payment with the specified bearer."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.010"
      domain := .personhoodAndRedress
      title := "Minor Compliance Cannot Authorize Sexual or Exploitative Proposals Under Incapacity"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.ContractConsentCoercionAndDuress.child_compliance_cannot_authorize
      dependsOn := ["K.PER.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
            readingIds := ["R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"]
            role := "Specifies `DecisionCapacity` and non-exploitative purpose as mandatory prerequisites of `ValidConsent`."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.MATT.18.6-10"
            readingIds := ["R.GA.MATT18.6.CHILD_AND_VULNERABLE_PROTECTION"]
            role := "Canonical warning establishing strict protective obligations toward children and vulnerable persons."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role := "Empirical safeguarding record documenting invalidation of purported minor assent."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For any decision `d` with `d.person.age < d.person.majority` and either `d.person.majority ≤ d.person.minimumAge .sexual` or `¬ d.person.canDecide .sexual`, every outward `r : Response` (including verbal acquiescence without physical resistance) fails both `ValidConsent (({ d with purpose := .sexual }).record r)` and `ValidConsent (({ d with purpose := .exploitative }).record r)`."
      boundaryNote :=
        "Applies unconditionally over all `r : Response` whenever the statutory age floor or developmental decision capacity fails; `no_response_only_classifier` in the same module proves outward response strings alone cannot distinguish valid from invalid consent."
      flipsUnderReadings := [] }

  , { id := "K.PER.011"
      domain := .personhoodAndRedress
      title := "Authority Exploitation of Conditioned Resources Voids a Two-Party Agreement"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.LawAndEthics.ContractConsentCoercionAndDuress.authority_exploitation_voids_two_party_contract
      dependsOn := ["K.PER.010"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
            readingIds := ["R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"]
            role := "Defines `Duress` to include conditioning independently controlled resources on assent."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.WP.PROV.14.31"
            readingIds := ["R.OTWP.PROV14.POVERTY_EXPLOITATION_INSULTS_MAKER"]
            role := "Wisdom indictment of leveraging material deprivation to exploit vulnerable parties."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JAS.5.1-6"
            readingIds := ["R.ER.JAS5.ECONOMIC_ACCOUNTABILITY"]
            role := "Canonical accountability warning against withholding owed goods under power asymmetry."
            kind := .thematicParallel }
        ]
      formalStatement :=
        "There exist two-party decision profiles `before` and `after` sharing identical `terms`, `Free` agreement satisfaction, and absence of explicit threat (`¬ threatened`), where `BindingAgreement Set.univ before` holds and `ValidConsent (after false)` remains intact, yet conditioning a resource controlled by the proposer yields `Duress (after true)` and refutes `BindingAgreement Set.univ after`."
      boundaryNote :=
        "Demonstrates that `Duress` via `controls ∩ conditioned` voids mutual bindingness even when every formal free-agreement test (`Free`) passes and no overt threat is issued."
      flipsUnderReadings := [] }

  , { id := "K.PER.012"
      domain := .personhoodAndRedress
      title := "Non-Derogable Dignity Floors Defeat Every Finite Welfare Breach Price"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors.DeviceExample.no_finite_breach_price
      dependsOn := ["K.PER.008"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Enforces non-derogable operational access and harm exclusions before welfare ranking."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rival aggregate welfare ordering that selects blanket closure whenever efficiency gain exceeds any finite penalty."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.RIVAL.NATURALISTIC_MORAL_REALISM"
            readingIds := ["R.PREM.RIVAL.SECULAR_MORAL_FLOOR"]
            role := "Secular moral-realism anchor supporting objective per-bearer dignity floors."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.SAMHSA.CDC.CRISIS.988"
            readingIds := []
            role := "Empirical crisis-access context for preserving emergency help routes."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For every finite natural penalty `price : ℕ` and every `c : Circumstance` (ordinary, emergency, or institutional pressure), there exists `gain : ℕ` with `welfare gain .screenLimit < welfare gain .blanket - price`, yet `institution.Selected devicePolicy c {.screenLimit, .blanket} (welfare gain) x ↔ x = .screenLimit`."
      boundaryNote :=
        "Grounded in `validAt_excludes_objective_harm` and `blanket_breach_iff` (where blanket device closure cuts the sole voice emergency-help route for bearer `0`); replacing lexicographic floor filtering with a finite breach price reverses the selection."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.013"
      domain := .personhoodAndRedress
      title := "Restorative Debt Remains Unpaid Without Claim-Specific Delivery to the Victim"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence.unpaid_without_victim_delivery
      dependsOn := ["K.PER.009"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.RESTORATIVE.SHERMAN"
            readingIds := ["R.EMP.RESTORATIVE.CONSENSUAL_CONFERENCING_GAIN", "R.EMP.RESTORATIVE.ABUSE_MEDIATION_CONTRAINDICATION"]
            role := "Empirical evidence distinguishing screened victim-directed restoration from coercive or unscreened processes."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Requires credited receipt by the actual injured claimant rather than punitive treasury payments."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.ISA.58.6-10"
            readingIds := ["R.OT.ISA.58.6-10.MATERIAL_RELEASE"]
            role := "Canonical linkage of justice to concrete material relief for injured parties."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Aggregate improvement can count a benefit to another person even while this incident's compensable balance remains unpaid."
            kind := .formalPremise }
        ]
      formalStatement :=
        "If `0 < s.owed w` and every action in `actions` posts `a.credit w (s.run before).findings = 0`, then `(s.run actions).owed w = s.owed w ∧ 0 < (s.run actions).owed w`."
      boundaryNote :=
        "Together with `restitution_is_claim_specific` and `sanctions_can_leave_full_claim` in the same module, proves that custody, state fines, acknowledgments, and deliveries credited to other incidents leave the victim's specific compensable balance completely unchanged."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM"] }

  , { id := "K.PER.014"
      domain := .personhoodAndRedress
      title := "Any Noncombatant Immunity Violation Refutes Permissibility Across All Resort Warrants"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.JustWarNoncombatantImmunityAndLimits.immunity_violation_refutes_permissibility
      dependsOn := ["K.PER.012"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Enforces noncombatant immunity as an absolute non-derogable conduct bar."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
            readingIds := ["R.PREM.ALLOC.AGGREGATE_SUM"]
            role := "Rival consequentialist calculus allowing targeting of noncombatants for sufficiently large projected benefit."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.MATT.5.3-48"
            readingIds :=
              [ "R.GA.MATT5.PERSONAL_VENGEANCE_SCOPE"
              , "R.GA.MATT5.NONRETALIATION_IN_ALL_ROLES"
              , "R.PHIL.ECE009.R1" ]
            role := "Canonical debate over strict limits on force and protection of the innocent."
            kind := .textualWitness }
        ]
      formalStatement :=
        "Whenever `ImmunityViolation s a` holds (there exists `p ∈ a.targets` with `Noncombatant s p`), `¬ JusInBello s a` holds and `¬ Permissible c s a` holds for every `ResortCase` `c`."
      boundaryNote :=
        "Establishes that `JusAdBellum` warrants and projected future benefits (see `no_retroactive_justification`) never override intentional targeting of a noncombatant; when no immunity breach occurs, separate micro-proportionality and defensive-necessity constraints (`lesser_safe_means_refute_force`) still govern force."
      flipsUnderReadings := ["R.PREM.ALLOC.AGGREGATE_SUM", "R.PHIL.ECE009.R1"] }

    /- =====================================================================
       Domain 3: Institutions and Safeguarding (17 entries: K.INS.001..K.INS.017)
       ===================================================================== -/
  , { id := "K.INS.001"
      domain := .institutionsAndSafeguarding
      title := "A Single Informative Report Crosses the Immediate Protection Threshold Below Preponderance"
      verdictKind := .computableThreshold
      leanDeclaration :=
        ``DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.ReportModel.single_report_triggers_protection
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.DEUT.19.15-21"
            readingIds := ["R.OT.DEUT.19.15-21.CORROBORATION", "R.OT.DEUT.19.15-21.EMERGENCY_VETO", "R.OT.DEUT.19.15-21.INQUIRY"]
            role := "The passage requires corroboration for a punishable charge and inquiry into disputed testimony. Extending that rule to interim protection requires a separate policy premise."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.DISCLOSURE.DELAY"
            readingIds := []
            role := "Empirical latency record showing survivors frequently disclose without contemporaneous second witnesses."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role := "Inquiry evidence on harm caused when institutions delay protective intake."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "In `cohortReport` (prior `5/100`, sensitivity `4/5`, false-alarm rate `19/95`), `falseAlarm < sensitivity`, `prior < ImmediateProtection.cutoff` (`1/11`), the exact posterior equals `4/23`, and `ImmediateProtection.cutoff < 4/23 < Preponderance.cutoff` (`1/2`)."
      boundaryNote :=
        "The stated prior, report rates and 1:10 loss ratio put 4/23 above the protection cutoff. Lowering the prior to 1/100 gives 4/103, below 1/11. Extending the judicial corroboration rule to veto emergency action is a constrained policy extension. Such a veto can block action while leaving the posterior and the loss-rule threshold unchanged."
      flipsUnderReadings := [] }

  , { id := "K.INS.002"
      domain := .institutionsAndSafeguarding
      title := "Applying Conviction Standards to Protective Decisions Creates Unbounded Delay Loss"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards.delay_excess_unbounded
      dependsOn := ["K.INS.001"]
      sourceBindings :=
        [ { sourceId := "SRC.OT.DEUT.19.15-21"
            readingIds := ["R.OT.DEUT.19.15-21.EMERGENCY_VETO", "R.OT.DEUT.19.15-21.CORROBORATION"]
            role := "The conviction rule supplies the judicial comparison. Requiring the same evidence for interim protection is a separate policy choice."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"]
            role := "Documented pattern of deferred intervention while awaiting definitive internal proof."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.DISCLOSURE.DELAY"
            readingIds := []
            role := "Empirical context for ongoing harm during prolonged non-intervention."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For every `bound ≥ 0`, there exists a cost structure `c : Costs` with `c.fp = 1`, `c.threshold < ImmediateProtection.cutoff`, `c.Optimal (1/2) .act`, and `bound < c.expectedLoss (1/2) (BeyondReasonableDoubt.decision (1/2)) - c.expectedLoss (1/2) .act`."
      boundaryNote :=
        "At posterior 1/2 and unit false-positive cost, increasing the false-negative cost to 2 * bound + 11 yields the stated excess loss. A separately imposed emergency veto can block protective action. Applying the conviction rule to that decision is a constrained policy extension. The loss inequality follows from the stated costs."
      flipsUnderReadings := [] }

  , { id := "K.INS.003"
      domain := .institutionsAndSafeguarding
      title := "Independent Accountability Holds Iff a Commissioned Eligible Non-Self Reviewer Is Robustly Truthful"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.Reality.InstitutionsPowerAndAccountability.EntrustedInstitution.independent_iff_exists_robust_review
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
            readingIds := ["R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"]
            role := "Characterizes gate-immune external accountability routes."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.1TIM.5.19-21"
            readingIds := ["R.ER.1TIM5.CORROBORATED_PUBLIC_ACCOUNTABILITY", "R.ER.1TIM5.GATEKEEPING_MISUSE_WARNING"]
            role := "Canonical requirement of impartial accountability without partiality or shielding of leaders."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"]
            role := "The inquiry documents cases of institutional self-protection and compromised review. In the model an eligible, commissioned non-self reviewer whose route is robust to all modeled controls suffices for independent accountability."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "In any `EntrustedInstitution g`, `g.IndependentAccountability p b` holds if and only if there exists a commissioned reviewer `i ∈ g.commissioned p b` satisfying `g.eligible p b i`, `apart : p ≠ i`, and `(g.reviewGame p b i apart).RobustTruthful`."
      boundaryNote :=
        "Exact equivalence over the `budget`, `evidence`, and `retaliation` lever set: `RobustTruthful` holds iff the reviewer's exposure set is empty, ruling out both self-review (`p = i`) and any single remaining principal control lever."
      flipsUnderReadings := [] }

  , { id := "K.INS.004"
      domain := .institutionsAndSafeguarding
      title := "Self-Policing Holds Iff Every Commissioned Review Route Remains Exposed to Control"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.Reality.InstitutionsPowerAndAccountability.EntrustedInstitution.selfPolicing_iff_exposed_routes
      dependsOn := ["K.INS.003"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
            readingIds := ["R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"]
            role := "Establishes the exact structural duality between operational robustness and self-policing capture."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.CR.3JOHN.9-11"
            readingIds := ["R.CR.3JOHN.INSTITUTIONAL_CAPTURE_DIAGNOSIS", "R.PHIL.PLW008.R1"]
            role := "Canonical witness to status-driven clerical capture via isolation and retaliatory exclusion."
            kind := .textualWitness }
        , { sourceId := "SRC.OT.WP.JER.7.1-11"
            readingIds := ["R.OTWP.JER7.ANTI_INSTITUTIONAL_IMMUNITY"]
            role := "Prophetic rejection of institutional sanctuary as a shield against accountability."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.WP.EZEK.34.1-16"
            readingIds := ["R.OTWP.EZEK34.ANTI_PREDATORY_LEADERSHIP_ACCOUNTABILITY"]
            role := "Prophetic indictment of extractive self-serving shepherds."
            kind := .thematicParallel }
        ]
      formalStatement :=
        "In any `EntrustedInstitution g`, `g.SelfPolicing p b` (review is available when no levers are pulled, yet some simultaneous lever closure blocks all review) holds if and only if `(g.commissioned p b).Nonempty` and `(g.exposure p b i).Nonempty` for every `i ∈ g.commissioned p b`."
      boundaryNote :=
        "As `mixed_capture_without_common_lever` proves in the same module, self-policing capture does not require a single shared lever across routes: one budget-exposed route and one evidence-exposed route still collapse together under joint closure."
      flipsUnderReadings := ["R.PHIL.PLW008.R1"] }

  , { id := "K.INS.005"
      domain := .institutionsAndSafeguarding
      title := "Complaint Withdrawal Does Not Determine Evidentiary Truth or Certify Falsity"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.LawAndEthics.DueProcessFairHearingAndRecusal.withdrawal_does_not_determine_truth
      dependsOn := ["K.INS.001"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.DISCLOSURE.DELAY"
            readingIds := []
            role := "Documents barriers to disclosure and observed delay in institutional cases. The paired complaint records establish that the docket status alone cannot determine accuracy."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.NOISE.KAHNEMAN"
            readingIds := []
            role := "Institutional judgment-audit context separating procedural docket status from factual accuracy."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.DEUT.19.15-21"
            readingIds := ["R.OT.DEUT.19.15-21.INQUIRY"]
            role := "Canonical mandate requiring diligent factual inquiry before issuing a verdict."
            kind := .textualWitness }
        ]
      formalStatement :=
        "It is false that every withdrawn complaint is inaccurate (`¬ ∀ c : Complaint, c.status = .withdrawn → ¬ c.Accurate`), and there exists no classifier `classify : ℕ → DocketStatus → Prop` satisfying `classify c.alleged c.status ↔ c.Accurate` for every `Complaint`."
      boundaryNote :=
        "Witnessed by `coercedComplaint` (accurate yet withdrawn under pressure) and `correctedComplaint` (inaccurate and withdrawn after receipt check); in `SafeguardingFormalVerificationSuite`, `Contract.withdrawal_iff_fidelity_at_every_status` enforces evidentiary fidelity across active and withdrawn statuses."
      flipsUnderReadings := [] }

  , { id := "K.INS.006"
      domain := .institutionsAndSafeguarding
      title := "Mandatory Safeguarding Duties Override Blanket Confidentiality Promises"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.ContractConsentCoercionAndDuress.Safeguarding.mandatory_safeguarding_overrides_blanket
      dependsOn := ["K.PER.010", "K.INS.001"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role := "Inquiry findings rejecting internal secrecy rules that block reporting of abuse."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.MATT.18.15-17"
            readingIds := ["R.GA.MATT18.15.PRIVATE_DISPUTE_SCOPE_NOT_ABUSE_MEDIATION", "R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING"]
            role := "The passage directs private reproof. A rule about the order of reproof and external reporting requires an additional policy premise."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.1COR.5.1-13"
            readingIds := ["R.ER.1COR5.ANTI_COVERUP_EXCLUSION", "R.PHIL.ECE014.R2"]
            role := "Canonical rejection of concealing grave harm behind communal silence."
            kind := .textualWitness }
        , { sourceId := "SRC.EMPX.SAMHSA.CDC.CRISIS.988"
            readingIds := []
            role := "Operational mandated-reporting context for imminent danger and child abuse."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "Whenever case `c` falls in `s.imminentDanger ∨ c ∈ s.childAbuse`, for both `Norm.legal` and `Norm.moral`, blanket confidentiality is incompatible with mandatory duty (`¬ Compatible (s.required basis) Set.univ`), a unique compliant blanket plan exists (`sent = s.required basis`), and every compliant blanket plan delivers `(c, s.designated c)`."
      boundaryNote :=
        "For imminent danger or child abuse, the designated notice duty entails reporting. Confidentiality remains compatible with that duty for promises outside the required notices. Extending private reproof into compulsory confrontation before an external report is a constrained policy extension."
      flipsUnderReadings := ["R.PHIL.ECE014.R2"] }

  , { id := "K.INS.007"
      domain := .institutionsAndSafeguarding
      title := "Static Twelve-Contract Compliance Still Permits Silent Refusal of Participation and Restoration"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel
      dependsOn := ["K.INS.003", "K.INS.005", "K.INS.006"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STRENGTHENED", "R.PREM.SAFE.STATIC_TWELVE"]
            role := "Separates baseline twelve-contract compliance from the strengthened suite."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.LUKE.17.1-4"
            readingIds := ["R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS", "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"]
            role := "Distinguishes forgiveness from role clearance while blocking arbitrary withholding of cleared privileges."
            kind := .textualWitness }
        ]
      formalStatement :=
        "The protocol `silentRefusal` (returning empty contact, empty disclosure acceptance, and empty privilege grants) satisfies `AllTwelve silentRefusal`, violates both `Contract.NonIgnoringParticipation` and `Contract.NonWithholdingRestoration`, and fails `StrengthenedSuite silentRefusal step deadline` for every restriction rule `step` and `deadline`."
      boundaryNote :=
        "Exact formal proof that the baseline twelve safeguarding contracts are insufficient against passive-refusal failure modes; restricting verification to `R.PREM.SAFE.STATIC_TWELVE` accepts `silentRefusal`."
      flipsUnderReadings := ["R.PREM.SAFE.STATIC_TWELVE"] }

  , { id := "K.INS.008"
      domain := .institutionsAndSafeguarding
      title := "Timely Evidentiary Reviews Still Permit Indefinite Provisional Freezes Without Hard Sunset"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Meta.SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze
      dependsOn := ["K.INS.007"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
            readingIds := ["R.PREMX.GOV.STRICT_LT_DUE_CUTOFF", "R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY"]
            role := "Contrasts hard deadline expiration (`t < deadline`) with discretionary indefinite holds."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STRENGTHENED", "R.PREM.SAFE.STATIC_TWELVE"]
            role := "Specifies `BoundedReview` as an independent strengthened safeguarding requirement."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For every `deadline : ℕ`, the `freeze` restriction rule matches `referenceRestriction deadline` identically on every recorded `review` (`∀ c t, (freeze c t).review = (referenceRestriction deadline c t).review`), yet fails `StrengthenedSuite referenceProtocol freeze deadline` because reported cases stay permanently restricted past `deadline`."
      boundaryNote :=
        "Demonstrates that verifying timely review logs alone does not certify bounded provisional holds; explicit deadline sunset (`expires`) and refutation-lift (`refutation_lifts`) checks are required."
      flipsUnderReadings :=
        ["R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY", "R.PREM.SAFE.STATIC_TWELVE"] }

  , { id := "K.INS.009"
      domain := .institutionsAndSafeguarding
      title := "Strengthened Safeguarding Suite Is Jointly Consistent for Every Positive Deadline"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.Meta.SafeguardingFormalVerificationSuite.reference_satisfies_strengthened
      dependsOn := ["K.INS.007", "K.INS.008"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STRENGTHENED"]
            role := "Certifies joint satisfiability of `AllTwelve`, non-ignoring participation, non-withholding restoration, and bounded review."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
            readingIds := ["R.PREMX.GOV.STRICT_LT_DUE_CUTOFF"]
            role := "Enforces strict `t < deadline` active hold semantics in `referenceRestriction`."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role := "Aligns reference intake, external referral, and mandatory reporting with inquiry findings."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.LUKE.17.1-4"
            readingIds := ["R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS", "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"]
            role := "Separates personal forgiveness from privilege clearance in Contract.SeparateRestoration; the philologically ruled-out unconditional-trust-restoration misreading (PHIL.PLW.006) would contradict this gate."
            kind := .textualWitness }
        ]
      formalStatement :=
        "For every `deadline : ℕ` satisfying `0 < deadline`, `StrengthenedSuite referenceProtocol (referenceRestriction deadline) deadline` holds."
      boundaryNote :=
        "Requires `0 < deadline` so initial protective intake at `t = 0` is consistent with strict expiration `t < deadline`; proves constructive logical consistency of the full strengthened suite without overclaiming institutional adoption. Adopting the unconditional-trust-restoration misreading of Luke 17:3-4 would conflict with Contract.SeparateRestoration, a flip closed philologically in PHIL.PLW.006."
      flipsUnderReadings := ["R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"] }

  , { id := "K.INS.010"
      domain := .institutionsAndSafeguarding
      title := "Strengthened Provisional Restrictions Terminate on Refutation or Deadline Across Withdrawals"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite.restriction_ended
      dependsOn := ["K.INS.005", "K.INS.009"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STRENGTHENED", "R.PREM.SAFE.STATIC_TWELVE"]
            role := "The strengthened suite requires release on refutation or deadline. The twelve base contracts permit continuing a restriction despite timely reviews."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
            readingIds := ["R.PREMX.GOV.STRICT_LT_DUE_CUTOFF", "R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY"]
            role := "Enforces automatic lifting at `deadline ≤ t` rather than rolling extensions."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.DSA.OECD.WILLIAMS.LAW"
            readingIds := ["R.EMPX.WILLIAMS.IRREVERSIBLE_ERROR_CONSTRAINT"]
            role := "Due-process governance context limiting irreversible or unbounded provisional sanctions."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For any protocol and restriction rule satisfying `StrengthenedSuite p step deadline`, any `RestrictionCase c`, and any tick `t`, if `deadline ≤ t` or `∃ s ≤ t, c.evidence s = .refuted`, then `(step c t).restricted = false`."
      boundaryNote :=
        "Uses `Contract.withdrawal_iff_fidelity_at_every_status` so an established refutation lifts the provisional hold permanently regardless of subsequent complaint-status changes, while unresolved holds still expire unconditionally at `deadline`. Timely review alone can coexist with a permanent restriction."
      flipsUnderReadings := ["R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY", "R.PREM.SAFE.STATIC_TWELVE"] }

  , { id := "K.INS.011"
      domain := .institutionsAndSafeguarding
      title := "Capture-Breaking Architecture Shifts Board and Reporting Equilibria From Silence to Disclosure"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding.CaptureBreakingArchitectureTheorem
      dependsOn := ["K.INS.003", "K.INS.004", "K.INS.006", "K.INS.009", "K.MAT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
            readingIds := ["R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"]
            role := "Supplies the conflict-free external desk eliminating principal budget, evidence, and retaliation vetoes."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT", "R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role := "Documents institutional failures in responding to disclosures. The charter model supplies the board incentives and reporting equilibria."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.CR.1PET.5.1-4"
            readingIds :=
              [ "R.CR.1PET5.NON_DOMINEERING_ACCOUNTABLE_ELDERS"
              , "R.CR.1PET5.BENEVOLENT_HIERARCHY_ETHOS"
              , "R.PHIL.ECE014.R1" ]
            role := "Canonical leadership norm opposing domineering institutional control."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.CR.HEB.13.17"
            readingIds := ["R.CR.HEB13.17.ACCOUNTABLE_PERSUASIVE_TRUST", "R.CR.HEB13.17.STRUCTURED_ECCLESIAL_DEFERENCE"]
            role := "Frames leadership trust as accountable stewardship rather than unchecked immunity."
            kind := .thematicParallel }
        ]
      formalStatement :=
        "Assume each seated member's harm averted is below the reputational cost, 0 < effort < credit, loss ≥ 0, and the replacement protocol satisfies all twelve contracts. For the same notice and review cases, the faulty charter suppresses leads in every board equilibrium and the replacement files in every board equilibrium. The respective unique reporting plans are silence and disclosure. The replacement breaks capture and meets case intake. A checklist guarantees intake exactly when it includes every intake check, and it guarantees all twelve contracts exactly when it includes all twelve checks. In the Simpson model the crude risk difference is -1/8 and the intervention risk difference is +1/4."
      boundaryNote :=
        "The board members, their preferences and the reputational cost are fixed. For each contract outside 0, 1 and 2, a protocol can fail that single contract and still have disclosure as its unique reporting equilibrium."
      flipsUnderReadings := ["R.PHIL.ECE014.R1"] }

  , { id := "K.INS.012"
      domain := .institutionsAndSafeguarding
      title := "Differentially Private Forgiving Audits Obey a Sharp Sustainable Deterrence Frontier"
      verdictKind := .computableThreshold
      leanDeclaration :=
        ``DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier.private_audit_deterrence_frontier
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.FORGIVING_DP_DETERRENCE"
            readingIds := ["R.PREM.SAFE.FORGIVING_DP_AUDIT"]
            role := "Specifies the exact closed-form deterrence supremum under pure differential privacy."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
            readingIds := ["R.PREMX.GOV.PURE_DP_FORGIVING_AUDIT", "R.PREMX.GOV.RAW_IDENTIFIED_DISCLOSURE_AUDIT"]
            role := "Contrasts pure-DP randomized audits with raw unnoised identified filings."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.DWORK.2006"
            readingIds := []
            role := "Foundational differential-privacy indistinguishability definition."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "For any symmetric `TrustGame G`, pure privacy factor `1 ≤ s`, and compliance false-alarm cap `a ∈ [0, 1]`, setting `r = min a (1 / (s + 1))`, the supremum `sSup (sustainableGains G s a)` over all one-period forgiving-PPE sustainable breach temptations equals `G.discount.rate * (G.R - G.P) * (s - 1) * r / (1 + G.discount.rate * r)`."
      boundaryNote :=
        "The capped-response audit attains the displayed bound. At perfect privacy the sustainable-gain set is {0}. A zero false-alarm budget also gives a zero bound at every finite privacy factor. The theorem asserts attainment and permits multiple maximizing audits."
      flipsUnderReadings := ["R.PREMX.GOV.RAW_IDENTIFIED_DISCLOSURE_AUDIT"] }

  , { id := "K.INS.013"
      domain := .institutionsAndSafeguarding
      title := "Coalition-Resistant Whistleblowing Escrow Exists Iff Accuracy and Penalties Clear Disruption"
      verdictKind := .exactHinge
      leanDeclaration :=
        ``DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk.coalition_escrow_feasible_iff
      dependsOn := ["K.MND.010", "K.INS.003"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.COALITION_WHISTLEBLOWING"
            readingIds := ["R.PREM.SAFE.COALITION_ESCROW"]
            role := "Formulates budget-balanced individual truth incentives and strict coalition false-report deterrence."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.WHISTLEBLOWING.DYCK"
            readingIds := []
            role := "Empirical evidence on fraud detection channels, whistleblower retaliation, and reporting incentives."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.GOV.WITNESS_CORROBORATION_INDEPENDENCE"
            readingIds := ["R.PREMX.GOV.BYZANTINE_INDEPENDENT_QUORUM"]
            role := "Connects independent verification accuracy to resistance against coordinated faulty filings."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For any whistleblowing `Environment e`, positive transferable disruption benefit `0 < D`, and coalition size `0 < k`, a nonnegative escrow implementing `UniqueTruthful` individual reporting and `StrictCoalitionDeterrence` (`FeasibleEscrow e D k`) exists if and only if `e.q * (D / k) < e.q ^ 2 * e.F - (1 - e.q) * e.R`."
      boundaryNote :=
        "Exact necessary and sufficient algebraic frontier (equivalently `F > (1 - q) * R / q^2 + (D / k) / q`); as `error_probability_surcharge_counterexample` proves, discounting disruption by error rate `(1 - q)` instead of accuracy `q` falsely predicts feasibility where no escrow exists."
      flipsUnderReadings := [] }

  , { id := "K.INS.014"
      domain := .institutionsAndSafeguarding
      title := "Safeguarding and Non-Fungible Justice Bridge Unifies Social Choice, Escrow, and Protected Elections"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge.SafeguardingAndNonFungibleJusticeFrontierBridgeTheorem
      dependsOn := ["K.PER.009"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
            readingIds := ["R.PREMX.GOV.ORDINAL_ARROW_IMPOSSIBILITY", "R.PREMX.GOV.SINGLE_PEAKED_OR_INTERPERSONAL"]
            role := "Supplies the unrestricted-domain comparison and the single-peaked ballot domain for the safeguarded election."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.COALITION_WHISTLEBLOWING"
            readingIds := []
            role := "Eligibility uses an `EscrowWindow` for individually truthful reports under independent audit."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.WITNESS_CORROBORATION_INDEPENDENCE"
            readingIds := ["R.PREMX.GOV.BYZANTINE_INDEPENDENT_QUORUM"]
            role := "Enforces `3f + 1` Byzantine `ProtectedFinality` thresholds inside every operational winner."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.STRENGTHENED_SAFEGUARDING"
            readingIds := ["R.PREM.SAFE.STATIC_TWELVE"]
            role := "Every eligible protocol satisfies the twelve base contracts (`AllTwelve`)."
            kind := .formalPremise }
        ]
      formalStatement :=
        "On an odd finite electorate (`Fintype.card V = 2 * k + 1`) and nonempty linear policy axis `A`, jointly establishes: Sen's liberal paradox (`¬ ∃ F, Acyclic F ∧ WeakPareto F ∧ MinimalLiberty F`), impossibility of real utility representation for `ℝ × ℝ` lexicographic order, exact real representation for integer-floor lexicographic order `ℤ × ℝ`, `EscrowCharacterization e`, and existence of a strategyproof, Pareto-efficient, majority-winning `SafeguardedElection` rule if and only if some agenda item is `Documented` and satisfies `AllTwelve`."
      boundaryNote :=
        "The impossibility conjunct concerns the joint requirements of acyclicity, weak Pareto and minimal liberty. The election uses single-peaked ballots on a linear axis and compares winners within the documented, operational agenda. Its majority and efficiency guarantees apply to that menu."
      flipsUnderReadings := ["R.PREMX.GOV.ORDINAL_ARROW_IMPOSSIBILITY"] }

  , { id := "K.INS.015"
      domain := .institutionsAndSafeguarding
      title := "Lockean Non-Coercion Proves Uninformative Penalties Compel Signatures Without Changing Assent"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism.Conscience.lockean_noncoercion
      dependsOn := ["K.PER.011"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
            readingIds := ["R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"]
            role := "Separates coercive reporting penalties from evidentially grounded inner conviction."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.ROM.14.1-23"
            readingIds := ["R.ER.ROM14.CONSCIENCE_PLURALISM"]
            role := "Canonical principle protecting conscientious conviction against coercive conformity."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.CONFORMITY.ASCH"
            readingIds := []
            role := "Empirical demonstration that social pressure elicits outward conformity contrary to private judgment."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "Given dissenting evidence (`InnerAssent e = false`), positive integrity cost `0 < integrity`, penalty `integrity < threat`, and positive uninformative likelihood weight `0 < weight`, updating `e` by `(weight, weight)` leaves `InnerAssent` unchanged (`≠ true`), whereas optimal `PublicSign` flips from uniquely `false` at threat `0` to uniquely `true` under `threat`."
      boundaryNote :=
        "Models penalties as uninformative likelihood multipliers `(weight, weight)`; `public_identifies_assent_iff` proves a single decoder recovers private assent from optimal public signatures if and only if `threat < integrity`."
      flipsUnderReadings := [] }

  , { id := "K.INS.016"
      domain := .institutionsAndSafeguarding
      title := "Neutral Harm-Floor Pluralism Protects Divided Worldviews While Rejecting Oath Surcharges"
      verdictKind := .deductiveTheorem
      leanDeclaration :=
        ``DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism.DividedCouncil.neutral_harm_floor_pluralism
      dependsOn := ["K.PER.012", "K.INS.015"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
            readingIds := ["R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"]
            role := "Grounds equal civil standing without compulsory creed oaths."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.SUBSIDIARITY_HOUSEHOLD_AUTONOMY"
            readingIds := ["R.PREMX.GOV.SUBSIDIARY_POLYCENTRIC_AUTONOMY"]
            role := "Balances plural community autonomy with universal individual harm floors."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.ROM.13.1-7"
            readingIds :=
              [ "R.ER.ROM13.FUNCTIONAL_QUALIFIED"
              , "R.ER.ROM13.STRICT_DEFERENCE"
              , "R.ER.ROM13.IRONIC_SUBVERSIVE"
              , "R.PHIL.ECE012.R1" ]
            role := "Canonical discussion of functional civic authority bounded by public harm prevention rather than conscience coercion."
            kind := .textualWitness }
        , { sourceId := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
            readingIds := ["R.EMPX.OSTROM.POLYCENTRIC_MONITORING"]
            role := "Empirical foundation for polycentric coexistence under shared boundary rules."
            kind := .empiricalCalibration }
        ]
      formalStatement :=
        "In `DividedCouncil`, there exists `fine : Council → ℕ` satisfying `NeutralLaw capacity fine` such that opposed religious and secular declarations both incur `fine = 0` on safe allocations, those saturated allocations are connected by safe single-community steps (`Reachable`), unanimous capacity overloads incur `fine = 1` under every worldview, and adding any positive `oathFine` (`0 < t`) breaks `NeutralLaw`."
      boundaryNote :=
        "Unanimous support cannot waive the individual capacity floor. A positive surcharge for an opposed declaration violates neutrality in this council. The civic-deference reading supplies no premise requiring a confessional oath or a surcharge for declining it."
      flipsUnderReadings := ["R.PHIL.ECE012.R1"] }

  , { id := "K.INS.017"
      domain := .institutionsAndSafeguarding
      title := "Aggregate Utilization Gains Can Exclude the Most Vulnerable Recipient Even as Funding Rises"
      verdictKind := .countermodelBoundary
      leanDeclaration :=
        ``DDF.Reality.InstitutionsPowerAndAccountability.ProvisionPipeline.utilization_gain_can_exclude_most_vulnerable
      dependsOn := ["K.PER.008", "K.INS.004"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SNAP.FINKELSTEIN.2019"
            readingIds := ["R.EMP.SNAP.AGGREGATE_ENROLLMENT", "R.EMP.SNAP.BEARER_TARGETED_NEED"]
            role := "Empirical RCT showing aggregate enrollment gains can bypass higher-need eligible recipients."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.CAMDEN.FINKELSTEIN.2020"
            readingIds := ["R.EMP.CAMDEN.INTERMEDIATE_COORDINATION_PROXY", "R.EMP.CAMDEN.TARGET_READMISSION_NULL"]
            role := "The linked Medicaid sample showed a rise in 14-day visits. The 95% interval for the trial's 180-day readmission difference includes both benefit and harm."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
            readingIds := ["R.PREM.ALLOC.BEARER_FLOOR"]
            role := "Requires bearer-level delivery accounting rather than aggregate utilization proxies."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.SUBSIDIARITY_HOUSEHOLD_AUTONOMY"
            readingIds := ["R.PREMX.GOV.SUBSIDIARY_POLYCENTRIC_AUTONOMY"]
            role := "Connects delivery-network bypass routes (`DeliveryNetwork.bypass_delivers`) to overcoming sole-office bottlenecks."
            kind := .formalPremise }
        ]
      formalStatement :=
        "For every positive scale `0 < u`, there exist two `ProvisionPipeline Bool` profiles `before` and `after` on the same two-person cohort, identical entitlements, identical budget ceiling `5 * u`, and identical total allocation, such that aggregate delivery strictly rises (`∑ before.delivered < ∑ after.delivered`) and allocated funding for the `MostVulnerable` bearer strictly rises to full entitlement, yet actual delivery to that most vulnerable bearer drops from strictly positive to `0`."
      boundaryNote :=
        "Aggregate utilization and funding for the most vulnerable person can rise while that person's receipt falls to zero. Receipt must be checked at that person. A partial decision repair can leave a denial in place. Correcting both operative sources suffices in the repair example, and the network model supplies a sufficient bypass condition for delivery."
      flipsUnderReadings :=
        ["R.EMP.SNAP.AGGREGATE_ENROLLMENT", "R.EMP.CAMDEN.INTERMEDIATE_COORDINATION_PROXY"] }
  ]

theorem mindPersonInstitutionsConclusions_ids_nodup :
    DDF.Sources.listNoDups (mindPersonInstitutionsConclusions.map ConclusionEntry.id) = true := by
  decide

theorem mindPersonInstitutionsConclusions_count :
    42 ≤ mindPersonInstitutionsConclusions.length := by
  decide

end DDF.Kernel
