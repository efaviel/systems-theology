import DDF.Sources.Schema

/-!
# Extended Modeling Premises and Rival Parameter Readings

Standalone extended registry of explicit philosophical, mathematical,
scientific-methodology, biological, cognitive, institutional-governance, and
comparative-worldview modeling premises entering the DDF formal kernel.
Each `SourceRecord` captures one transparent non-textual premise (`SRC.PREMX.*`),
disjoint from `SRC.PREM.*` in `DDF.Sources.Premises`, and
`premiseExtendedReadings` exposes competing interpretive parameter settings
(`R.PREMX.*`) so disputed modeling choices remain explicit and inspectable.
-/

namespace DDF.Sources

namespace InternalPremisesExtended1
def mkPremiseX (id title domain formalRole mathematicalStatement contestabilityNote : String) :
    SourceRecord :=
  { id := id
    title := title
    payload := .premise
      { domain := domain
        formalRole := formalRole
        mathematicalStatement := mathematicalStatement
        contestabilityNote := contestabilityNote } }

def mkReadingX (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool) : ReadingOption :=
  { readingId := readingId
    sourceId := sourceId
    label := label
    originalBasis := originalBasis
    formalParameterTag := formalParameterTag
    isContested := isContested }

end InternalPremisesExtended1
open InternalPremisesExtended1

/-- Extended canonical registry of 45 explicit modeling premises spanning
physics and cosmology, mathematics and proof power, biology and animal ethics,
mind and AI alignment, economics and institutional governance, and the
remaining rival worldviews in the comparative arena. -/
def premiseExtendedSources : List SourceRecord :=
  [ /- Physics and Cosmology Premises (8) -/
    mkPremiseX
      "SRC.PREMX.PHYS.BGV_PAST_BOUNDARY"
      "Past Geodesic Incompleteness Boundary vs Non-Singular Quantum Bounce"
      "Physics and Cosmology"
      "Formalizes proper-parameter bounds on expanding FLRW timelike geodesics and tests boundary conditions in DDF.DeepReality.BGVGeodesicIncompleteness and DDF.Groundings.PhyslibCosmologyFLRWBridge."
      "For a regular scale factor a(t) > 0 with positive comoving momentum p > 0 and average expansion rate H_avg >= h > 0 along a past-directed timelike radial geodesic, properTime(a, p, s, t) is strictly bounded above via slowness(a, p, t) = arsinh(a(t) / p) and properParameter_bound, forcing past geodesic incompleteness unless H_avg <= 0 or a non-singular bounce violates the classical expansion hypothesis."
      "Quantum-gravity bounce models, emergent-universe scenarios, and steady contracting-to-expanding cosmologies contest whether classical past geodesic incompleteness implies an absolute beginning of physical reality."

  , mkPremiseX
      "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
      "Thermodynamic Arrow of Time, Doubly Stochastic Mixing, and the Past Hypothesis"
      "Physics and Cosmology"
      "Separates time-symmetric microscopic permutations from entropy-increasing doubly stochastic mixing in DDF.Physics.ThermodynamicsEntropyAndArrowOfTime and DDF.DeepReality.NonEquilibriumFluctuationTheorems."
      "Under any reversible permutation sigma, Shannon entropy is invariant (permutation_preserves_entropy), whereas any doubly stochastic transition matrix T satisfies H(T p) >= H(p) (markov_entropy_monotone), with strict increase iff T mixes distinct probability values (markov_entropy_lt_iff); explaining persistent macroscopic entropy growth therefore requires an asymmetric low-entropy boundary condition (Past Hypothesis)."
      "Cosmologists and philosophers of physics debate whether the low-entropy initial state is a brute nomic boundary law, an anthropic multiverse selection effect, or evidence of teleological boundary preparation."

  , mkPremiseX
      "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
      "Born-Rule Path Measure and Quantum Measured-Work Thermodynamic Uncertainty Relation"
      "Physics and Quantum Thermodynamics"
      "Establishes exact two-point quantum Crooks balance, Jarzynski equality, and measured-work precision bounds in DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR and DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation."
      "For a unitary drive U with Born transition probabilities born(U, i, j) = ||U_{j,i}||^2 and Gibbs path weights pathMass(E, beta, U), forward and reverse protocols satisfy quantum_crooks_log_ratio and quantum_jarzynski; for any time-antisymmetric current (J, K), squared protocol mean obeys protocolMean(J, K)^2 <= (1 - exp(-D_KL)) * protocolMean(J^2, K^2) and quantum_measured_work_tur bounded by average quantum dissipation."
      "Interpretations of quantum mechanics dispute whether the Born rule is a fundamental stochastic law, a branch-counting decision rule in Everettian worlds, or an emergent typicality measure."

  , mkPremiseX
      "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
      "Observer-Weighted Fine-Tuning Measure Sensitivity and Selection Protocol Dependence"
      "Cosmology and Measure Theory"
      "Exposes how parameter-window likelihoods depend on prior measure choice, production yield, and search-versus-designated sampling protocols in DDF.Interop.MeasureTheoreticFineTuning and DDF.Extensions.FineTuningAndMeasureProblems."
      "Given prior measure mu and observer weight w, observerPosterior_event depends on both window width and local yield (equal_width_unequal_observer_mass), while uniform sensitivity equals posterior mass iff yield is constant (posterior_eq_sensitivity_iff); moreover, designated-slot hit odds are invariant under trial count (designated_odds_neutral_iff) whereas searched-any-hit odds increase strictly with independent ensemble size (searched_odds_increase_iff)."
      "Defenders of cosmic fine-tuning arguments and multiverse theorists disagree over canonical parameter measures on unbounded domains, normalizability, and whether our universe behaves as a designated or searched draw."

  , mkPremiseX
      "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
      "Noether Conservation Laws in Closed Systems vs Open-System Providential Interaction"
      "Physics and Philosophy of Providence"
      "Distinguishes exact energy conservation in isolated time-translation-invariant Lagrangians from dissipative or externally coupled trajectories in DDF.Physics.NoetherSymmetryAndConservation and DDF.Theology.PrayerPetitionAndProvidentialInteraction."
      "For time-invariant Euler-Lagrange dynamics (EulerLagrange.shift), energy is conserved along isolated trajectories, whereas adding external coupling or drag yields strictly antitone or nonconstant mechanical energy (damped_energy_nonconstant_iff); non-capricious providential responsiveness (nonCapriciousResponsiveness) can therefore interact consistently without contradicting closed-system Noether theorems."
      "Critics argue that physical conservation laws empirically close the energy-momentum ledger of the universe, while interactionists contend conservation laws are conditional on causal isolation."

  , mkPremiseX
      "SRC.PREMX.PHYS.PHYSICAL_CLOSURE_VS_OPENNESS"
      "Microphysical Causal Closure vs Macro-Level Effective-Information Emergence and Openness"
      "Philosophy of Physics and Emergence"
      "Quantifies strict macro-scale effective-information gain over noisy micro-transitions in DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure and DDF.Physics.QuantumDecoherenceAndMeasurement."
      "For a stochastic transition kernel T and coarse-graining map C, effective information EI(C(T)) can strictly exceed EI(T) (exists_strict_causal_emergence), with both determinism and non-degeneracy strictly improving at the macro level (both_scores_improve), demonstrating that micro-level completeness does not exhaust macro-scale explanatory or causal power."
      "Strict reductionists interpret higher macro effective information as an epistemic artifact of noise-averaging rather than genuine downward causal openness."

  , mkPremiseX
      "SRC.PREMX.PHYS.THERMODYNAMIC_ERASURE_COST"
      "Landauer Erasure Heat Floor, Maxwell's Demon Feedback Bounds, and Redundant Reset Heat"
      "Information Thermodynamics"
      "Proves exact heat lower bounds for irreversible bit resets, feedback work extraction, and redundant local record erasure in DDF.Physics.ThermodynamicsEntropyAndArrowOfTime, DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits, and DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat."
      "Resetting an arbitrary bit distribution p to zero requires thermal bath entropy gain >= H(p), specializing to heat >= k_B * T * ln 2 for a fair bit (landauer_heat_bound); feedback extraction satisfies greatest_mean_work with deficit equal to tilted KL divergence (feedback_gap_eq_kl), and local resets of redundant reports dissipate heat bounded below by each marginal entropy drop (local_reset_heat_of_redundant_reports)."
      "Debates persist over microscopic reversibility loopholes, finite-time dissipation overhead above the quasistatic Landauer floor, and whether physical computation faces ultimate thermodynamic limits."

  , mkPremiseX
      "SRC.PREMX.PHYS.SPACETIME_FOLIATION_ETERNITY"
      "Relativistic Causal Structure, Discrete Causal-Set Reconstruction, and Divine Eternity"
      "Relativity and Philosophy of Time"
      "Formalizes Minkowski causal order, non-isomorphic discrete causal wirings with identical interval abundances, and omniscient stability across time in DDF.Physics.SpacetimeCausalityAndRelativity, DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness, and DDF.Theology.ClassicalAttributesCoherence."
      "In Minkowski spacetime, CausalLE forms a reflexive transitive partial order (CausalLE.trans) invariant under Lorentz transformations without a unique global simultaneity hyperplane; discrete causal structures with identical local interval counts can still fail to be isomorphic (same_abundance_non_isomorphic), framing the choice between foliation-independent atemporal eternity and cosmic-time temporal relation."
      "A-theorists appeal to preferred cosmological FLRW foliations or quantum-gravity discreteness to preserve objective temporal becoming, whereas B-theorists and classical atemporalists align relativity with tenseless eternity."

    /- Mathematics, Information and Proof Power Premises (7) -/
  , mkPremiseX
      "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
      "Diagonal Fixed-Point Theorem, Formal Incompleteness, and Undefinability of Truth"
      "Mathematical Logic and Metamathematics"
      "Unifies Cantor, Lawvere, Rice, Tarski, and Godel incompleteness via abstract diagonalization in DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel and DDF.Groundings.FoundationGodelIncompletenessBridge."
      "Every sufficiently expressive consistent RE arithmetic theory T leaves some standard-true sentence independent (peano_godel, godel_of_consistency), cannot prove its own consistency sentence (consistency_unprovable), cannot internally define standard truth (arithmetic_tarski, internal_truth_schema_impossible), and fails to identify truth from syntactic proof profiles alone (proof_profile_does_not_determine_truth)."
      "Formalists and deflationists deny that incompleteness implies non-mechanistic mind or Platonist ontology, treating it strictly as an internal boundary of formal deductive systems."

  , mkPremiseX
      "SRC.PREMX.MATH.KOLMOGOROV_INCOMPRESSIBILITY"
      "Prefix-Free Kolmogorov Complexity, Counting Incompressibility, and Signal vs Noise"
      "Algorithmic Information Theory"
      "Establishes Kraft-McMillan bounds and exact counting fractions of incompressible binary strings in DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility and DDF.Interop.AlgorithmicInformationAndMDL."
      "For any machine U, at most 2^k - 1 binary programs have length strictly less than k (card_shortPrograms), so among all 2^n strings of length n, the incompressible fraction with K_U(x) >= n - c satisfies incompressible_fraction >= 1 - 2^(-c); high compressibility therefore serves as an exponentially sharp discriminator between structured laws and generic noise."
      "Kolmogorov complexity K_U(x) is uncomputable and defined only up to an additive machine constant, requiring bounded computable proxies such as MDL or statistical compression in practice."

  , mkPremiseX
      "SRC.PREMX.MATH.AUDITED_CASCADE_LEARNING"
      "Zero-One Law for Infinite Audited-Cascade Learning Schedules vs Finite-Schedule Error Floors"
      "Stochastic Learning and Social Epistemology"
      "Separates finite from infinite audit schedules in sequential social information cascades in DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw."
      "In a binary cascade with private signal accuracy a in (1/2, 1) and audit set A subset Nat, every finite audit schedule A subset [0, M] suffers a strictly positive Bayes decision error floor bounded below by wrongPrefix_error_floor, whereas any infinite schedule A (even density-zero powersOfTwo) drives both audit-majority and Bayesian posterior error probability to 0 (audited_bayes_error_probability, powersOfTwo_learning)."
      "Real institutions operate on finite lifespans with costly audits and changing environments, making the rate of convergence and non-stationarity critical alongside asymptotic zero-one laws."

  , mkPremiseX
      "SRC.PREMX.MATH.MEASURE_ZERO_VS_IMPOSSIBILITY"
      "Distinction Between Measure-Zero Events and Logical or Physical Impossibility"
      "Measure Theory and Probability Foundations"
      "Distinguishes probability-zero sets from empty sets across continuous parameter spaces and infinite trajectories in DDF.Interop.MeasureTheoreticFineTuning and DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge."
      "On any atomless probability space (Omega, mu), every singleton {omega} satisfies mu({omega}) = 0 despite being nonempty and realizable, and countable unions of null sets remain null; consequently, mu(E) = 0 does not logically entail E = empty, nor does almost-sure convergence rule out non-empty exceptional sample paths."
      "Applying Cournot's principle to treat designated measure-zero outcomes as practically impossible is contested whenever events are specified post hoc or across uncountable parameter spaces."

  , mkPremiseX
      "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
      "Layered Categorical Non-Equivalence, Structural Realism, and Nominalist Compression Limits"
      "Philosophy of Mathematics and Category Theory"
      "Establishes strict non-equivalence between syntactic, physical, biological, experiential, semantic, and personal categories in DDF.Reality.LayeredCategories and DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality."
      "Each forgetful layer functor physicalToSyntax, lifeToPhysics, experienceToLife, personToExperience, and meaningToSyntax fails to be a categorical equivalence (no_equivalence_realizes), and process counit multiplicity prevents unique syntactic decoding of repair histories (repair_no_decoder, duplicate_readings_separate_decoders)."
      "Nominalists and eliminative reductionists argue that non-equivalence of idealized formal categories reflects representational choice rather than irreducible ontological strata."

  , mkPremiseX
      "SRC.PREMX.MATH.CAUSAL_DAG_ACYCLICITY_PROVENANCE"
      "Strictly Ranked Causal DAG Acyclicity, Replica Propagation, and Stale-State Repair"
      "Causal Inference and Provenance Theory"
      "Guarantees cycle freedom via strict rank increase and characterizes exact reachability and stale-replica repair in DDF.Foundations.CausalGraphsAndProvenance and DDF.Interop.CausalDoCalculusAndIdentifiability."
      "In a RankedDAG (edges, rank) where edges a b -> rank a < rank b, every transitive path strictly increases rank and forbids self-loops (RepairContract.acyclic); a state update at root can reach site last iff G.Pos root last (propagation_iff_reachable), and stale copied verdicts are repaired exactly by propagating corrected records along reachable paths (stale_replica_repair)."
      "Systems with simultaneous equilibrium feedback or cyclic temporal loops challenge pure acyclic DAG modeling unless unrolled across explicit time-indexed stages."

  , mkPremiseX
      "SRC.PREMX.MATH.STEMMA_MODAL_DEPTH_LIMIT"
      "Modal-Depth Horizon on Finite Witness Reconstruction and Ground-Termination Tests"
      "Modal Logic and Textual Stemmatics"
      "Proves that modal formulas of bounded depth cannot distinguish a finite terminating chain from an infinite non-terminating ray in DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit."
      "For every depth d, Chain d satisfies GroundTerminates while Ray fails GroundTerminates (chain_terminates, ray_does_not_terminate), yet both satisfy the exact same modal formulas phi of depth(phi) <= d (chain_ray_agree_up_to_depth); hence no finite-depth modal test certifies global ground termination (no_finite_modal_test_for_ground_termination)."
      "Textual critics and metaphysicians debate how much extra-local prior structure or global finiteness assumptions are justified to overcome finite-horizon observational underdetermination."

    /- Biology, Evolution and Animal Ethics Premises (6) -/
  , mkPremiseX
      "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
      "Homeostatic Checkpoint Teleonomy, Morphogenetic Canalization, and Design Inference Limits"
      "Philosophy of Biology and Systems Biology"
      "Models multi-checkpoint failure suppression, morphogenetic canalization basins, and staged chemical yield penalties in DDF.Biology.GeneRegulatoryNetworksAndHomeostasis, DDF.Biology.DevelopmentalMorphogenesisAndCanalization, and DDF.Physics.InformationThermodynamicsAndLife."
      "Independent cellular checkpoints suppress runaway failure multiplicatively (runaway_probability, bernoulli_checkpoint_witness) unless a common-cause defect correlates failures (common_failure_countermodel), while bounded perturbations remain within canalized attractors (bounded_forcing_stays); simultaneously, multi-stage synthesis suffers exponential yield attrition (onePotYield_factorization) absent assisted coupling."
      "Evolutionary biologists explain apparent biological purpose (teleonomy) through natural selection on self-stabilizing regulatory networks, whereas design theorists dispute whether blind search explains the origin of coordinated multi-checkpoint architectures."

  , mkPremiseX
      "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
      "Price Equation, Fisher Fundamental Selection Dynamics, and Contingency vs Convergence"
      "Evolutionary Biology and Population Genetics"
      "Formalizes exact trait-change decomposition, viability selection variance growth, and transmission-bias reversals in DDF.Biology.EvolutionaryPopulationGenetics and DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS."
      "Mean trait change obeys the exact Price identity Cov(w, z) + E(w * delta_z) (price_equation), and pure viability selection yields nondecreasing mean fitness proportional to fitness variance (fisher_fundamental_theorem, mean_fitness_nondecreasing); however, negative transmission bias can reverse directional selection (price_reversal_counterexample), and absent variants cannot be selected regardless of fitness (absent_type_counterexample)."
      "Gouldian contingency theorists stress historical accidents and missing mutational variants, whereas convergence theorists emphasize repeatable adaptive attractors under shared physical constraints."

  , mkPremiseX
      "SRC.PREMX.BIO.SENTIENT_NOCICEPTION_MORAL_WEIGHT"
      "Sentient Nociception, Silent Vulnerability Floors, and Bioethical Care Weighting"
      "Animal Ethics and Bioethics"
      "Proves that signal-only triage underfunds silent sufferers and establishes vulnerability-weighted care floors in DDF.Biology.BioethicsEmbodiedVulnerabilityAndCare and DDF.Biology.NeuralCodingAndPlasticity."
      "For patients sharing identical observable WelfareSigns while differing in concealed pain need, any prescription rule factoring solely through public signs can underfund the silent sufferer (silent_encounter_can_be_underfunded), whereas enforcing vulnerability_weighted_care_floor strictly separates protected optima from utility-maximizing abandonment (abandonment_and_protection)."
      "Contractarians and anthropocentric ethicists dispute the moral weight assigned to non-linguistic sentient creatures relative to rational agents and how to estimate silent nociception empirically."

  , mkPremiseX
      "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"
      "Deep-Time Pre-Human Animal Suffering Accounting and Observational Silence Limits"
      "Animal Theodicy and Formal Epistemology"
      "Separates mortal observational silence from postmortem animal-repair classification in DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness and DDF.Reality.GoodPrivationAndSuffering."
      "Because an unrecorded repair event produces identical mortal traces under both repaired and unrepaired histories, no mortal observation protocol classifies animal restoration (silence_cannot_classify_animal_repair, no_episode_classifier_general), while archived deep-time pain panels retain their full mortal likelihood ratio unless paired with observable predictions (later_restoration_preserves_pain_ratio)."
      "Philosophers dispute whether non-human animals possess narrative bearer continuity capable of internal defeat of suffering, and whether biological lawfulness justifies pre-human predation."

  , mkPremiseX
      "SRC.PREMX.BIO.EMBODIED_ORGANISMIC_CONTINUITY"
      "Embodied Organismic Continuity, Two-Signal Self-Recognition, and Non-Duplicate Restoration"
      "Philosophy of Biology and Personal Identity"
      "Connects immune self-versus-non-self discrimination and embodied vulnerability with numerical non-duplicate resurrection continuity in DDF.Biology.ImmunologySelfVsNonSelfRecognition and DDF.Theology.NewCreationResurrectionAndContinuity."
      "Immunological self-recognition requires independent two-signal costimulation to beat low-prevalence false-positive traps (two_signal_costimulation_gain, duplicate_signal_countermodel); likewise, embodied restoration distinguishes a numerically continuous renewed bearer from a qualitatively matched fresh copy (restored_victim_and_fresh_copy, copy_delivery_condition_iff), since a copy cannot receive redress owed to the original injured organism."
      "Animalists identify human persons strictly with biological organisms, whereas psychological-continuity and constitutional theorists contest how embodied identity bridges biological disruption."

  , mkPremiseX
      "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
      "Trophic Cascade Resilience, Irreversible Planetary Tipping Traps, and Intergenerational Discounting"
      "Ecology and Intergenerational Ethics"
      "Formalizes keystone food-web cascades, irreversible tipping traps under over-extraction, and cohort protection floors against pure time discounting in DDF.Biology.EcosystemTrophicNetworksAndResilience, DDF.DeepReality.PlanetaryBoundariesAndSustainability, and DDF.Extensions.IntergenerationalObligationsAndEcology."
      "Losing a basal producer triggers trophic collapse absent functional redundancy (keystone_cascade, functional_redundancy); once boundary pressure exceeds tip(i), every subsequent policy remains trapped above tipping (irreversible_tipping_trap, restraint_after_tip); furthermore, any positive discount rate eventually prefers advancing finite gain over larger future loss (eventual_preference_iff), violating CohortFloor unless extraction is capped."
      "Growth economists defend positive social discount rates based on expected future wealth and capital productivity, while ecological ethicists advocate near-zero pure time preference and hard planetary ceilings."

    /- Mind, Language and AI Alignment Premises (7) -/
  , mkPremiseX
      "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
      "Behavioral-Probe Equivalence vs Phenomenal Qualia and Moral Standing Classifiability"
      "Philosophy of Mind and Cognitive Science"
      "Proves behavioral-probe equivalence leaves hidden experiential states and standing underdetermined absent a shared decoder in DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality."
      "Two interactive machines m and n agree on every adaptive behavioral Probe iff their public repertoires coincide (repertoire_eq_iff_probes_agree), yet projection-equivalent hidden states can differ on direct experiential standing (profile_eq_of_projection); standing across a population is publicly classifiable iff a shared decoder separates presence from absence on observable histories (standingClassifiable_iff)."
      "Illusionists and analytical functionalists reject any phenomenal remainder beyond complete counterfactual behavioral and internal causal dispositions."

  , mkPremiseX
      "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
      "Compositional Formal Semantics, Reference Grounding, and Intentional Content"
      "Philosophy of Language and Semantics"
      "Distinguishes syntactic derivation soundness from model-theoretic reference and world-indexed propositional content in DDF.MindAndLanguage.SemanticsReferenceAndTruth and DDF.DeepReality.MontagueCompositionalLinguistics."
      "Compositional denotation satisfies substitution and instantiation soundness (denote_subst, derivation_sound), mapping sentences to world-sets content(models, p); however, syntactic token distributions alone underdetermine semantic reference and intentional truthmakers across distinct interpretations (meaningToSyntax_not_equivalence in DDF.Reality.LayeredCategories)."
      "Use-theoretic and distributional-semantics proponents argue that rich multimodal statistical co-occurrence and sensorimotor grounding suffice for intentional reference without primitive mental semantics."

  , mkPremiseX
      "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
      "Exponential-Tilt Goodhart Phase Transitions and Menu-Safety Margin Boundaries"
      "AI Alignment and Optimization Theory"
      "Characterizes exact optimization-pressure collapse thresholds under exponential tilting and bounded-error menu safety in DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift and DDF.Extensions.AIAlignmentAndGoodhartTaxonomy."
      "Under exponential proxy tilt weight(w, s, beta) = w * exp(beta * s), proxy score rises strictly with beta (proxy_strictMono) while true value peaks at a unique finite beta* (unique_peak, exact_phase_transition) and collapses to zero as beta -> infinity (value_tendsto_zero) unless KL regularization satisfies regularized_safety_iff; similarly, tiny mean proxy error permits arbitrarily high regret on rare traps (rareTrap_small_mean_error)."
      "Alignment engineers debate whether iterative online oversight, ensemble reward models, or conservative regularization prevent Goodhart phase transitions in frontier systems."

  , mkPremiseX
      "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
      "Finite-Budget Scalable Oversight, Omission Defenses, and Deceptive Verification Gaming"
      "AI Safety and Verification Games"
      "Proves exact inspection-budget thresholds where deceptive omission strategies defeat finite verification audits in DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames."
      "In an inspection game over k distinct exclusion vulnerabilities with verifier check budget < k, an adversarial agent can choose an omitted defect outside the inspected subset and pass audit (omission_defense_accepts, one_check_obfuscation); sound verification holds iff inspection covers the full exclusion basis (exclusion_budget_iff) or forces binding prior commitment."
      "Proponents of debate and mechanistic interpretability contend that cross-examination and white-box internals reduce the effective vulnerability dimension below black-box inspection lower bounds."

  , mkPremiseX
      "SRC.PREMX.MIND.COMPRESSED_RISK_FIDELITY"
      "Posterior-Collision Risk Gaps and Lossless Compression Criteria for Risk Reporting"
      "Decision Theory and Risk Communication"
      "Characterizes exact necessary and sufficient conditions for a compressed risk summary map r : X -> Y to preserve optimal Bayes risk across all cost ratios in DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk."
      "For any finite signal-state law j and summary map r : X -> Y, full-information Bayes risk satisfies bayesRisk(id) <= bayesRisk(r) (full_information_risk_le); merging two positive-mass signals x, z with distinct posteriors P(true | x) < P(true | z) creates a strict risk gap at the midpoint cost threshold (midpoint_risk_gap), so r preserves Bayes risk for every (fp, fnCost) iff r never collides distinct posteriors (compressed_report_preserves_all_risks_iff)."
      "Operational risk officers balance exact posterior sufficiency against human cognitive bandwidth, privacy constraints, and discrete traffic-light reporting conventions."

  , mkPremiseX
      "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
      "Speech-Act Illocutionary Commitment, Good-Faith Disclosure, and Covenant Formation"
      "Pragmatics and Ethics of Testimony"
      "Formalizes how concealed material plans and false disclosures vitiate covenant eligibility and produce bad-faith commitments in DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant."
      "A recorded CovenantOffer binds in good faith iff material plans are truthfully disclosed prior to acceptance (eligible_recorded_iff); an undisclosed material plan renders the offer ineligible (undisclosed_material_plan_ineligible), false disclosure blocks valid duty issuance (false_disclosure_blocks_issue), and concealed breaches can remain locally profitable absent independent audit (profitable_concealment_of_breach)."
      "Strict textualists in contract law prioritize objective written expressions over unstated speaker intentions, whereas covenantal pragmatics treats good-faith disclosure as constitutive of illocutionary binding."

  , mkPremiseX
      "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
      "Scaffolded Habit Consolidation, Feedback Accuracy, and Compliance-vs-Formation Separation"
      "Developmental Psychology and Moral Formation"
      "Separates outward compliance snapshots from genuine agency formation and characterizes rest, load, and feedback limits on habit consolidation in DDF.Reality.HumanBecomingAndDevelopment and DDF.CorruptionAndFormation.HumanDevelopmentalStages."
      "Identical observable compliance histories are compatible with opposite internal formation states, ruling out compliance-only estimators (identical_compliance_different_formation, no_compliance_only_estimator); durable growth requires non-overloaded practice windows, restorative rest (rest_restores_overloaded_practice), and accurate feedback (inaccurate_feedback_blocks_consolidation)."
      "Behaviorist training programs rely heavily on observable compliance metrics, while developmental virtue theorists insist scaffolded agency cannot be coerced or reduced to short-run compliance."

    /- Economics, Law, Social Choice and Institutional Governance Premises (9) -/
  , mkPremiseX
      "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
      "Arrow Ultrafilter Dictatorship, Multi-Objective Strategyproofness, and Interpersonal Comparability"
      "Social Choice Theory and Welfare Economics"
      "Formalizes Arrow's impossibility via decisive ultrafilters and characterizes safe strategyproof Pareto aggregation on single-peaked domains in DDF.FrontierDiscovery.SocialChoiceArrowUltrafilterTheorem and DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary."
      "Over finite voters and at least 3 alternatives, any SocialWelfareFunction satisfying WeakPareto and Independence of Irrelevant Alternatives induces a principal ultrafilter of decisive coalitions, forcing a dictator (arrow_impossibility_dictator); escaping impossibility requires either domain restrictions such as single-peaked median rules (filtered_median_spec, safe_strategyproof_pareto_exists_iff) or richer interpersonal utility comparisons."
      "Welfare economists disagree over whether interpersonal cardinal comparisons are scientifically measurable or whether ordinal domain restrictions better respect pluralistic autonomy."

  , mkPremiseX
      "SRC.PREMX.GOV.HALL_NONFUNGIBLE_MATCHING"
      "Hall Marriage Boundary for Non-Fungible Bearer-Indexed Allocation and Counterpart Blindness"
      "Combinatorics and Distributive Justice"
      "Establishes exact Hall matching requirements for bearer-indexed redress and proves aggregate welfare scores cannot distinguish victim receipt from bystander transfers in DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary."
      "A non-fungible allocation satisfies every injured bearer's claim iff the compatibility bipartite graph meets Hall's neighborhood condition across all subsets; aggregate total-welfare maxima can award resources to uninjured bystanders while leaving victims unrepaired (bystander_is_unrepaired_maximum), proving no counterpart-blind scalar score certifies redress (total_cannot_recognize_redress, no_counterpart_blind_verdict)."
      "Prioritarians and utilitarian planners argue that approximate proxy targeting achieves acceptable administrative welfare when exact bearer-level matching faces prohibitive transaction costs."

  , mkPremiseX
      "SRC.PREMX.GOV.OPTIMAL_TRANSPORT_BEARER_REDRESS"
      "Bearer-Preserving Optimal-Transport Redress and Swapped-Delivery Wasserstein Separation"
      "Optimal Transport and Restorative Justice"
      "Proves exact minimum delay cost over bearer-preserving settlements and constructs swapped deliveries with zero aggregate date distance yet positive bearer delay in DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress."
      "For balanced dated claims c and receipts r, the minimum total delay across all bearer-preserving bijections equals the cumulative cut discrepancy cutDiscrepancy(c, r) and is attained by monotone ordered matching (least_bearer_preserving_delay_cost); swapping two bearers' delivery dates yields aggregate date Wasserstein-1 distance 0 while forcing minimum bearer-preserving delay cost 2 (swapped_delivery_separation)."
      "Aggregate macro-accounting metrics routinely track marginal date distributions rather than bearer-preserving couplings, hiding individualized harm from misrouted or delayed compensation."

  , mkPremiseX
      "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
      "Pure Differential Privacy Composition, Confidential Disclosure Risk, and Forgiving Deterrence Trade-Offs"
      "Privacy Engineering and Institutional Mechanism Design"
      "Connects sequential differential-privacy composition and raw-filing leakage with forgiving repeated-game audit deterrence in DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure and DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence."
      "Raw identity-tagged complaint filings violate pure epsilon-differential privacy for every finite epsilon (rawFiling_not_private), whereas randomized response satisfies pure privacy (randomizedResponse_private) and composes additively under independent coins (basicSequentialComposition) while shared randomness breaks joint privacy (sharedCoin_joint_not_private); tightening privacy narrows the feasible forgiving-deterrence budget."
      "Governance designers face a genuine normative trade-off between shielding vulnerable complainants via mathematical privacy noise and preserving high-power evidentiary accountability."

  , mkPremiseX
      "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
      "Gate-Exposure Immunity, Impartial Reassignment, and Independent Review Route Robustness"
      "Institutional Accountability and Due Process"
      "Characterizes veto-proof independent review routes and impartial adjudicator reassignment in DDF.Reality.InstitutionsPowerAndAccountability, DDF.LawAndEthics.DueProcessFairHearingAndRecusal, and DDF.DeepReality.FormalGovernanceProtocolVerification."
      "A ReviewRoutes structure is Robust against every simultaneous closure of exposed gates iff there exists an eligible route i with empty exposure set exposure(i) = empty (ReviewRoutes.robust_iff_protected_route); similarly, FairHearing survives reassignment iff affected parties receive notice, response rights, full primary disclosure, and an adjudicator outside parties union implicated (fair_reassignment_iff, outsidePanel_spec)."
      "Small local institutions often object to maintaining fully external, unexposed adjudication panels on grounds of cost, trust, and relational subsidiarity."

  , mkPremiseX
      "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
      "Strict `today < due` Review Cutoff Semantics and Bounded Provisional-Hold Expiration"
      "Formal Governance Protocol Verification"
      "Enforces strict expiration cutoffs (`today < due` for active authorization and hard `deadline` release for provisional restrictions) in DDF.Meta.SafeguardingFormalVerificationSuite and DDF.PracticalRules."
      "Under strict cutoff semantics (`today < due`), authorization expires at the exact due date (`today = due`) rather than drifting indefinitely, and BoundedReview requires both recording a faithful finding at some t <= deadline (review_due) and releasing every unresolved provisional restriction at deadline (expires, stays_lifted); weakening the cutoff permits timely-reviewing protocols to freeze cases indefinitely (timely_reviews_can_still_freeze)."
      "Administrators sometimes favor inclusive `today <= due` grace periods or discretionary rolling extensions during complex investigations, contesting strict automatic sunset rules."

  , mkPremiseX
      "SRC.PREMX.GOV.SUBSIDIARITY_HOUSEHOLD_AUTONOMY"
      "Polycentric Commons Governance, Household Autonomy, and Protective Intervention Boundaries"
      "Political Economy and Household Governance"
      "Models self-governing commons quotas, household formation autonomy, and non-delaying crisis escalation floors in DDF.Economics.CommonsGovernanceAndPolycentricRules, DDF.HouseholdsAndEducation, and DDF.Reality.InstitutionsPowerAndAccountability."
      "In a renewable commons with overdraft > 0, polycentric local quotas sustain stock when aggregate harvest stays within sustainableYield, while household formation operates by gift and voluntary stewardship rather than coercive purchase (education_does_not_purchase_salvation); however, when local actors breach safeguarding harm floors, external escalation must bypass sole-office chokepoints (DeliveryNetwork.bypass_delivers)."
      "Communitarians and centralized regulators disagree on the exact severity threshold at which higher-tier protective intervention legitimately overrides household or local-association autonomy."

  , mkPremiseX
      "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
      "Valid Decision Capacity, Anti-Duress Consent, and Voluntary Civic Pluralism"
      "Law, Political Philosophy, and Theology of Freedom"
      "Defines multi-condition valid consent, excludes exploitative or incapacitated compliance, and secures neutral harm floors under civic pluralism in DDF.LawAndEthics.ContractConsentCoercionAndDuress, DDF.LawAndEthics.FreedomOfConscienceAndCivicPluralism, and DDF.Theology.GraceFreedomAndNonCoercivePersuasion."
      "ValidConsent requires decision capacity, non-exploitative terms, material disclosure, and uncoerced exit; incapacity or exploitative terms invalidate every formal affirmation (incapacity_excludes_all_responses, exploitative_terms_exclude_all_responses, child_compliance_cannot_authorize), while neutral harm floors protect conscience without requiring civic unanimity (neutral_harm_floor_pluralism, floor_with_voluntary_protection)."
      "Paternalists and thick perfectionist states contest where protective nudges cross into coercive compulsion and how far religious or ideological associations may condition voluntary membership."

  , mkPremiseX
      "SRC.PREMX.GOV.WITNESS_CORROBORATION_INDEPENDENCE"
      "Byzantine Quorum Intersection, Independent Testimony Corroboration, and Costly Disclosure Cutoffs"
      "Evidentiary Law and Distributed Consensus"
      "Establishes quorum intersection bounds under adversarial faults and characterizes when independent or costly testimonies overcome low priors in DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum, DDF.History.HistoricalInferenceAndBayesianTestimony, and DDF.Theology.MiraclesNaturalLawAndEpistemicDiscernment."
      "In a committee of size n >= 3f + 1 with at most f faulty witnesses, every two quorums of size q > (n + f) / 2 intersect in at least one honest signer (quorum_intersection_safety, certified_agreement); independently corroborated witnesses drive posterior odds arbitrarily high (independent_unanimity_eventually_crosses), whereas pure copies leave posterior odds frozen at a single report (copies_preserve_posterior) and costly disclosures require clearing exact prior cutoffs (costly_report_prior_cutoff)."
      "Historical and legal scholars dispute how to establish witness independence empirically and how to separate genuine costly integrity from ideological or social-incentive pressures."

    /- Remaining Rival Worldview and Comparative Arena Premises (8) -/
  , mkPremiseX
      "SRC.PREMX.RIVAL.CLASSICAL_THOMISTIC_SIMPLICITY"
      "Rival Worldview Premise: Classical Thomistic Divine Simplicity and Pure Act"
      "Comparative Worldviews (DDF.Rivals.ClassicalThomisticSimplicity)"
      "Formalizes aseity, non-composition, pure actuality (ActusPurus), timeless immutability, and the modal-collapse boundary in DDF.Rivals.ClassicalThomisticSimplicity."
      "Under GroundLaws, aseity entails NonComposition and ActusPurus (simplicity_of_aseity), every accessible contingent traces to a pure uncomposed ground (accessible_reaches_pure_ground), and pure act entails TimelessImmutability (timeless_of_pure_act); however, identifying divine act with intrinsic necessity risks ModalCollapse unless creative intention terminates extrinsically without altering divine essence."
      "Thomists maintain that divine simplicity secures absolute aseity while preserving free creation through extrinsic denomination; neo-classical critics contend simplicity forces modal collapse or denies real divine responsiveness."

  , mkPremiseX
      "SRC.PREMX.RIVAL.MOLINISM_MIDDLE_KNOWLEDGE"
      "Rival Worldview Premise: Molinism, Middle Knowledge, and Counterfactuals of Creaturely Freedom"
      "Comparative Worldviews (DDF.Rivals.MolinismAndMiddleKnowledge)"
      "Models pre-volitional counterfactuals of creaturely freedom (CCF), feasible world menus, and meticulous providence without causal determinism in DDF.Rivals.MolinismAndMiddleKnowledge."
      "Given a CCF profile t mapping creation decrees C to free creaturely traces (A x B), MiddleKnowledge holds logically between NaturalKnowledge (all logically possible worlds) and FreeKnowledge (actualize t d); t determines the Feasible subset of worlds (feasibleAt_iff), granting unrestricted refraining (unrestricted_refraining) and meticulous sovereignty over feasible histories (providence_and_sovereignty) without every logically possible world being feasible."
      "Critics press the grounding objection, questioning what makes contingent counterfactuals of libertarian freedom true prior to any divine creative decree or creaturely choice."

  , mkPremiseX
      "SRC.PREMX.RIVAL.PANENTHEISM_COSMIC_MIND"
      "Rival Worldview Premise: Panentheism, Interior Cosmic Mind, and Essential-Cosmos Co-Suffering"
      "Comparative Worldviews (DDF.Rivals.PanentheismAndCosmicMind)"
      "Formalizes the cosmos as a proper interior subset of divine reality with immediate co-suffering and tests free refraining from creation in DDF.Rivals.PanentheismAndCosmicMind."
      "Modeling creaturely domains as proper parts of a cosmic interior (world_proper, part_proper) yields immediate divine co-suffering of every interior distress episode (immediate_cosuffering) and shows distinct global lives can project to identical finite perspectives (same_perspectives_distinct_lives); however, treating the cosmos as essential to divine life strictly excludes free creative refraining (essential_excludes_free_refraining)."
      "Panentheists value intimate immanence and empathetic solidarity in suffering, whereas classical transcendent theists object to compromising divine aseity, creative freedom, and the Creator-creature ontological distinction."

  , mkPremiseX
      "SRC.PREMX.RIVAL.STOIC_DETERMINISM_VIRTUE"
      "Rival Worldview Premise: Stoic Providential Determinism and Virtue Sufficiency"
      "Comparative Worldviews (DDF.Rivals.StoicVirtueAndDeterminism)"
      "Models deterministic Logos providence, compatibilist faculty assent, integrity under misfortune, and the wound-redress hinge in DDF.Rivals.StoicVirtueAndDeterminism."
      "A deterministic Logos fixes a unique providential course from any initial state (unique_providential_course) while preserving compatibilist rational assent (compatibilist_witness) and internal virtue integrity under external loss (integrity_under_misfortune); yet whenever external injury carries positive moral weight w > 0, inner virtue alone cannot certify baseline restoration without concrete external delivery (wound_and_redress_hinge, delivery_necessary_for_baseline_iff)."
      "Critics challenge Stoic determinism on moral responsibility and contend that classifying severe external harm or injustice as merely indifferent undervalues concrete victim redress."

  , mkPremiseX
      "SRC.PREMX.RIVAL.EXISTENTIALISM_ABSURDISM"
      "Rival Worldview Premise: Existentialism, Absurd Silence, and Intersubjective Project Ethics"
      "Comparative Worldviews (DDF.Rivals.ExistentialismAndAbsurdism)"
      "Formalizes authentic agency under cosmic silence, project-tribunal abstention on opposed rankings, and permanent mortal unredressed loss in DDF.Rivals.ExistentialismAndAbsurdism."
      "Free project commitment remains intelligible under cosmic silence (agency_under_silence), yet anonymous project-only tribunals must abstain on opposed value rankings (opposed_rankings_abstain), making universal intersubjective respect a distinct normative hinge (intersubjective_hinge); within MortalHistory, any deficit exceeding cumulative receipts at life's close stays permanently unredressed (permanently_unredressed_iff)."
      "Existentialists affirm radical honesty and self-authored responsibility without metaphysical illusions, while moral realists and theists press the grounding of universal respect and unhealed mortal horror."

  , mkPremiseX
      "SRC.PREMX.RIVAL.AUGUSTINIAN_REFORMED_ECT"
      "Rival Worldview Premise: Augustinian-Reformed Eternal Conscious Torment and Infinite-Dignity Gravity"
      "Comparative Worldviews (DDF.Rivals.AugustinianReformedECT)"
      "Models federal headship, infinite offense gravity against infinite dignity, graded execution, and remission extinguishing warrants in DDF.Rivals.AugustinianReformedECT."
      "Defining offenseGravity(affront, dignity) = affront * dignity on ENat makes any positive affront against infinite dignity yield infinite gravity (gravity_at_infinite_dignity), so under MandatoryFullCollection without remission, finite periodic collections never exhaust the warrant; conversely, remission extinguishes all outstanding warrants completely (remission_extinguishes_warrants), while FederalHeadship vs AccountabilityRequiresPersonalAgency marks the imputation hinge."
      "Conditionalists and universalists contest whether finite creatures can incur infinite moral culpability, whether federal imputation satisfies personal-agency fairness, and whether unending conscious torment fits proportional justice."

  , mkPremiseX
      "SRC.PREMX.RIVAL.CONDITIONAL_IMMORTALITY"
      "Rival Worldview Premise: Conditional Immortality and Ontological-Contingency Cessation"
      "Comparative Worldviews (DDF.Rivals.ConditionalImmortalitySteelman)"
      "Models contingent creaturely immortality, finite proportionate sentencing, complete victim delivery, and terminal cessation upon refusal in DDF.Rivals.ConditionalImmortalitySteelman."
      "Under conditional rule, every creature receives a fair hearing and proportionate finite sentence bounded by cutoff(f, p) = desert + 2 before settling permanently into communion (on accept) or ceased non-existence (on refuse), satisfying JusticeCompleteBy and fair_delivery while avoiding infinite conscious torment (ExperiencesSanction ceases once settled at ceased)."
      "Traditional ECT defenders argue biblical destruction language denotes ongoing ruin rather than cessation of being, whereas universalists question whether irreversible annihilation represents maximal restorative triumph."

  , mkPremiseX
      "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
      "Rival Worldview Premise: Universal Reconciliation and Persuasive Teleological Victory"
      "Comparative Worldviews (DDF.Rivals.UniversalReconciliationSteelman)"
      "Models teleological attraction to the good, unending truthful grace, recurring review plans, and non-coercive consent in DDF.Rivals.UniversalReconciliationSteelman."
      "Under TeleologicalAttraction, choosing a lesser substitute requires cognitive or volitional obstruction (aiming_at_substitute_requires_obstruction); if sustained UnendingTruthfulGrace and RestorativeJudgment remove obstruction along a well-founded deliberation descent, no lucid agent makes a final clear-eyed refusal of the good (no_final_refusal_of_wellFounded_deliberation, hinge_iff_two_valued_descent), reconciling all through NonCoercion and WelcomesConsent."
      "Libertarian critics dispute whether finite wills necessarily obey well-founded descent under full light, questioning whether guaranteed universal consent subtly curtails genuinely open permanent refusal."

    /- Hinge Tightening and Separation Premises (4) -/
  , mkPremiseX
      "SRC.PREMX.H1.PRODUCTION"
      "Hinge 1 Premise: Concrete Efficient Production vs. Primitive Normative Grounding"
      "Ontology and Meta-Ethics (DDF.Kernel.HingeClosureFoundations)"
      "Separates whether optimal world actualization requires a concrete efficient producer (Eleatic bridge) or permits primitive non-causal normative grounding."
      "Under eleatic_code_separation, enabling the concrete-producer constraint rules out a purely abstract value ground while leaving both concrete impersonal laws and personal minds admissible."
      "Axiarchists (Leslie, Rescher, Rice) reject applying efficient-causality rules to ultimate grounding, while Eleatic critics hold that abstract rankings alone are causally inert."

  , mkPremiseX
      "SRC.PREMX.H1.RESTORER.CODE"
      "Hinge 1 Premise: Independent Restorer Specification Capacity vs. Derived Rule"
      "Algorithmic Information and Ontology (DDF.Kernel.HingeClosureFoundations)"
      "Isolates whether an impersonal selector leaves n independently variable restorer implementations to encode (requiring n <= 2^k suffix bits) or determines the restorer via a short computable rule."
      "When a fixed selector leaves n distinguishable restorer architectures unspecified, any injective k-bit suffix satisfies n <= 2^k; if a fixed rule f derives the restorer from selector s, Kolmogorov cost grows by at most a constant."
      "Invariance of universal prefix machines prevents a language-independent bit ordering on a single fixed pair without an independently justified common code."

  , mkPremiseX
      "SRC.PREMX.H2.OBSERVATION.BRIDGE"
      "Hinge 2 Premise: Matched Observable Forecasts vs. Unconstrained Post-Death Resolution"
      "Epistemics and Theodicy (DDF.Kernel.HingeClosureFoundations)"
      "Separates empirically bounded mortal distress/openness rates from unobserved post-death resolution likelihood ratios."
      "By free_resolution_extension, holding full mortal cost masses g = P_G(C) and n = P_N(C) fixed still admits every nonnegative post-death resolution factor r >= 0 on normalized joint probabilities."
      "Unless theological or testimonial premises independently link mortal signs to final resolution odds, mortal epidemiology alone cannot point-identify the resolution offset."

  , mkPremiseX
      "SRC.PREMX.H4.AGENCY.ORDER"
      "Hinge 4 Premise: Scalar Continuation Dominance vs. Pareto-Incomparable Autonomous Self-Rule"
      "Decision Theory and Philosophy of Action (DDF.Kernel.HingeClosureFoundations)"
      "Isolates the exact agency-ordering axiom separating almost-sure settlement from coherent fully informed permanent refusal."
      "By guise_or_incomparable, a uniform positive scalar continuation advantage for assent with vanishing perceptual and optimization error forces stayChance -> 0 and measure-zero endless deliberation; conversely, treating communion (1, 0) and independent self-rule (0, 1) as Pareto-incomparable leaves every refusal lottery maximal with stayChance = 1."
      "Thomistic and universalist accounts (Aquinas ST I-II q.10 a.2, Hart, Talbott) argue rational will targets the universal good, whereas incomplete-preference and libertarian accounts (Raz, Walls) argue autonomous self-rule can remain an incomparable end."
  ]

/-- Competing interpretive parameter choices (`R.PREMX.*`) linked to explicit
modeling premises in `premiseExtendedSources`. -/
def premiseExtendedReadings : List ReadingOption :=
  [ /- Physics and Cosmology Readings (15) -/
    mkReadingX
      "R.PREMX.PHYS.BGV_FINITE_PAST_BOUNDARY"
      "SRC.PREMX.PHYS.BGV_PAST_BOUNDARY"
      "Past Geodesic Boundary Requires Beginning Condition"
      "Interprets positive average expansion H_avg > 0 and finite past proper time as pointing to a cosmic origin boundary."
      "phys.past_boundary=finite_geodesic_origin"
      true

  , mkReadingX
      "R.PREMX.PHYS.QUANTUM_BOUNCE_PAST_ETERNAL"
      "SRC.PREMX.PHYS.BGV_PAST_BOUNDARY"
      "Non-Singular Quantum Bounce Evades Past Boundary"
      "Drops global H_avg > 0 via a pre-bounce contracting phase or quantum-gravity regulator so physical history extends past-eternally."
      "phys.past_boundary=quantum_bounce_past_eternal"
      true

  , mkReadingX
      "R.PREMX.PHYS.PAST_HYPOTHESIS_LOW_ENTROPY"
      "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
      "Objective Low-Entropy Past Hypothesis Boundary"
      "Posits a contingent, ultra-low-entropy early cosmological boundary condition driving unidirectional macroscopic entropy growth."
      "phys.arrow_of_time=past_hypothesis_boundary"
      true

  , mkReadingX
      "R.PREMX.PHYS.TYPICALITY_FLUCTUATION_ARROW"
      "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
      "Local Fluctuation or Multiverse Branch Arrow"
      "Treats local entropy gradients as statistical fluctuations or anthropically selected expanding pockets without a global initial constraint."
      "phys.arrow_of_time=fluctuation_or_multiverse"
      true

  , mkReadingX
      "R.PREMX.PHYS.BORN_TUR_DISSIPATION_BOUND"
      "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
      "Exact Born-Rule Quantum Dissipation Precision Bound"
      "Enforces quantum_measured_work_tur so current precision is strictly capped by forward-backward quantum dissipation."
      "phys.quantum_tur=born_dissipation_bound"
      false

  , mkReadingX
      "R.PREMX.PHYS.BORN_FUNDAMENTAL_VS_EMERGENT"
      "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
      "Primitive Stochastic Born Measure vs Everettian Branch Weight"
      "Treats ||U_{j,i}||^2 either as an irreducible transition law or as an emergent decision weight over unitary branches."
      "phys.born_rule_status=primitive_vs_emergent"
      true

  , mkReadingX
      "R.PREMX.PHYS.UNIFORM_PARAMETER_MEASURE"
      "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
      "Uniform Prior Measure on Bounded Parameter Window"
      "Evaluates fine-tuning likelihoods using Lebesgue-uniform priors where observer posterior matches geometric width sensitivity."
      "phys.fine_tuning_measure=uniform_window"
      true

  , mkReadingX
      "R.PREMX.PHYS.OBSERVER_WEIGHTED_SELECTION_MEASURE"
      "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
      "Non-Uniform Yield and Searched-Ensemble Conditioning"
      "Accounts for declining observer yield across parameter windows and distinguishes searched-hit ensembles from designated-slot odds."
      "phys.fine_tuning_measure=observer_weighted_searched"
      true

  , mkReadingX
      "R.PREMX.PHYS.CLOSED_CONSERVATION_ONLY"
      "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
      "Universally Closed Noether Conservation Ledger"
      "Assumes the physical universe is causally isolated everywhere, excluding any external energy-momentum or state coupling."
      "phys.conservation_scope=globally_closed"
      true

  , mkReadingX
      "R.PREMX.PHYS.OPEN_SYSTEM_PROVIDENTIAL_COUPLING"
      "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
      "Conditional Closed-System Conservation Permitting Open Coupling"
      "Applies Noether conservation strictly to isolated subsystems while allowing consistent non-capricious providential interaction."
      "phys.conservation_scope=open_system_compatible"
      true

  , mkReadingX
      "R.PREMX.PHYS.STRICT_MICROPHYSICAL_CLOSURE"
      "SRC.PREMX.PHYS.PHYSICAL_CLOSURE_VS_OPENNESS"
      "Strict Microphysical Completeness Excluding Downward Causation"
      "Treats micro-state transitions as causally exhaustive and macro effective-information gains as merely descriptive compression."
      "phys.causal_closure=strict_micro_complete"
      true

  , mkReadingX
      "R.PREMX.PHYS.MACRO_CAUSAL_EMERGENCE_OPEN"
      "SRC.PREMX.PHYS.PHYSICAL_CLOSURE_VS_OPENNESS"
      "Macro-Scale Effective-Information Causal Emergence"
      "Treats strict EI gain under coarse-graining as genuine higher-level causal efficacy and structural openness."
      "phys.causal_closure=macro_causal_emergence"
      true

  , mkReadingX
      "R.PREMX.PHYS.LANDAUER_HEAT_FLOOR"
      "SRC.PREMX.PHYS.THERMODYNAMIC_ERASURE_COST"
      "Irreversible Logical Erasure Bounded by Landauer Heat Floor"
      "Enforces heat >= k_B * T * ln 2 per fair bit erased and per redundant local record reset."
      "phys.erasure_cost=landauer_floor_enforced"
      false

  , mkReadingX
      "R.PREMX.PHYS.ATEMPORAL_ETERNITY"
      "SRC.PREMX.PHYS.SPACETIME_FOLIATION_ETERNITY"
      "Foliation-Invariant Atemporal Divine Eternity"
      "Aligns relativistic lack of absolute simultaneity with timeless divine transcendence over the full causal manifold."
      "phys.time_eternity=foliation_invariant_atemporal"
      true

  , mkReadingX
      "R.PREMX.PHYS.PREFERRED_COSMIC_FOLIATION"
      "SRC.PREMX.PHYS.SPACETIME_FOLIATION_ETERNITY"
      "Preferred Cosmological Foliation and Objective Temporal Becoming"
      "Privileges cosmic rest-frame time or discrete causal-set growth so divine relation tracks unfolding temporal stages."
      "phys.time_eternity=preferred_foliation_temporal"
      true

    /- Mathematics, Information and Proof Power Readings (11) -/
  , mkReadingX
      "R.PREMX.MATH.TRUTH_TRANSCENDS_SYNTAX"
      "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
      "Semantic Truth Strictly Outruns Formal Proof Profiles"
      "Reads Godel and Tarski theorems as certifying an irreducible gap between objective mathematical truth and finite RE proof systems."
      "math.incompleteness=semantic_truth_transcends"
      true

  , mkReadingX
      "R.PREMX.MATH.FORMALIST_SYNTAX_SCOPE"
      "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
      "Deflationary Formalist Reading of Incompleteness"
      "Treats incompleteness strictly as a syntactic boundary of fixed RE languages without metaphysical commitments beyond proof hierarchies."
      "math.incompleteness=deflationary_formalist"
      true

  , mkReadingX
      "R.PREMX.MATH.SHORT_PROGRAM_STRUCTURE_SIGNAL"
      "SRC.PREMX.MATH.KOLMOGOROV_INCOMPRESSIBILITY"
      "High Compressibility Discriminates Lawful Structure from Noise"
      "Uses exponential rarity of short programs (<= 2^k - 1) to anchor MDL simplicity priors and reject chance noise hypotheses."
      "math.kolmogorov=compressibility_signal"
      true

  , mkReadingX
      "R.PREMX.MATH.INFINITE_SPARSE_AUDIT_CONVERGENCE"
      "SRC.PREMX.MATH.AUDITED_CASCADE_LEARNING"
      "Infinite Sparse Audit Schedule Achieves Asymptotic Truth"
      "Commits to unbounded recurring audits (even density-zero powersOfTwo) to drive cascade learning error to 0."
      "math.audit_schedule=infinite_zero_error"
      false

  , mkReadingX
      "R.PREMX.MATH.FINITE_HORIZON_AUDIT_FLOOR"
      "SRC.PREMX.MATH.AUDITED_CASCADE_LEARNING"
      "Finite Institutional Horizon Retains Positive Error Floor"
      "Evaluates real epistemic systems under finite M where wrongPrefix_error_floor imposes irreducible nonzero error."
      "math.audit_schedule=finite_positive_floor"
      true

  , mkReadingX
      "R.PREMX.MATH.MEASURE_ZERO_NONEMPTY_POSSIBILITY"
      "SRC.PREMX.MATH.MEASURE_ZERO_VS_IMPOSSIBILITY"
      "Measure-Zero Events Remain Logically and Physically Possible"
      "Distinguishes mu(E) = 0 strictly from E = empty so continuous singletons and null exceptional paths stay realizable."
      "math.measure_zero=possible_not_empty"
      false

  , mkReadingX
      "R.PREMX.MATH.COURNOT_PRACTICAL_IMPOSSIBILITY"
      "SRC.PREMX.MATH.MEASURE_ZERO_VS_IMPOSSIBILITY"
      "Cournot Practical Exclusion of Pre-Specified Null Events"
      "Treats pre-designated measure-zero outcomes as practically excluded in empirical model testing."
      "math.measure_zero=cournot_practical_exclusion"
      true

  , mkReadingX
      "R.PREMX.MATH.LAYERED_STRUCTURAL_REALISM"
      "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
      "Ontic Structural Realism Across Non-Equivalent Layers"
      "Treats categorical non-equivalence across syntax, physics, life, experience, and persons as reflecting genuine stratified structure."
      "math.structural_ontology=layered_structural_realism"
      true

  , mkReadingX
      "R.PREMX.MATH.NOMINALIST_SYNTACTIC_COMPRESSION"
      "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
      "Nominalist Reading Treating Categories as Descriptive Shorthand"
      "Interprets higher-level categorical invariants as useful formal summaries without positing distinct non-physical strata."
      "math.structural_ontology=nominalist_shorthand"
      true

  , mkReadingX
      "R.PREMX.MATH.ACYCLIC_RANKED_PROVENANCE"
      "SRC.PREMX.MATH.CAUSAL_DAG_ACYCLICITY_PROVENANCE"
      "Strict Ranked-DAG Acyclicity for Causal Provenance"
      "Requires rank-increasing causal edges to exclude cycles and guarantee exact reachability-based stale-replica repair."
      "math.causal_structure=strict_ranked_dag"
      true

  , mkReadingX
      "R.PREMX.MATH.FINITE_DEPTH_STEMMA_UNDERDETERMINED"
      "SRC.PREMX.MATH.STEMMA_MODAL_DEPTH_LIMIT"
      "Finite Modal Depth Leaves Global Termination Underdetermined"
      "Recognizes that bounded-depth local stemma checks cannot certify global ground termination without external finiteness premises."
      "math.stemma_horizon=finite_depth_underdetermined"
      true

    /- Biology, Evolution and Animal Ethics Readings (10) -/
  , mkReadingX
      "R.PREMX.BIO.TELEONOMY_EVOLVED_CHECKPOINTS"
      "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
      "Naturalistic Teleonomy via Evolved Regulatory Checkpoints"
      "Explains biological robustness and canalization entirely through historical selection on homeostatic feedback loops."
      "bio.teleonomy=evolved_naturalistic_checkpoints"
      true

  , mkReadingX
      "R.PREMX.BIO.DESIGN_INFERENCE_COORDINATED_ORIGIN"
      "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
      "Teleological Design Inference Over Coordinated Multi-Stage Origins"
      "Treats multi-checkpoint coordination and steep one-pot yield attrition as evidentially favoring intelligent agency."
      "bio.teleonomy=design_inference_coordinated"
      true

  , mkReadingX
      "R.PREMX.BIO.CONTINGENCY_DOMINATED_EVOLUTION"
      "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
      "Historical Contingency and Mutational Absence Dominate Outcomes"
      "Emphasizes absent-type barriers and transmission reversals so replaying life's tape diverges radically."
      "bio.evolution_pattern=contingency_dominated"
      true

  , mkReadingX
      "R.PREMX.BIO.CONVERGENCE_CONSTRAINED_ATTRACTORS"
      "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
      "Adaptive Convergence Toward Repeatable Functional Attractors"
      "Emphasizes Fisher selection gradients and biophysical optima driving recurrent evolutionary emergence of core traits."
      "bio.evolution_pattern=convergent_attractors"
      true

  , mkReadingX
      "R.PREMX.BIO.SENTIENT_VULNERABILITY_FLOOR"
      "SRC.PREMX.BIO.SENTIENT_NOCICEPTION_MORAL_WEIGHT"
      "Direct Moral Weight and Protection Floor for Silent Sentient Pain"
      "Allocates care by underlying vulnerability rather than outward communication alone, blocking abandonment of silent sufferers."
      "bio.animal_standing=vulnerability_weighted_floor"
      true

  , mkReadingX
      "R.PREMX.BIO.SIGNAL_ONLY_WELFARE_TRIAGE"
      "SRC.PREMX.BIO.SENTIENT_NOCICEPTION_MORAL_WEIGHT"
      "Observable-Signal-Only Allocation Triage"
      "Conditions care prescriptions strictly on observable communicative signals, accepting risk of underfunding silent nociception."
      "bio.animal_standing=observable_signal_triage"
      true

  , mkReadingX
      "R.PREMX.BIO.DEEP_TIME_REPAIR_EPISTEMICALLY_OPEN"
      "SRC.PREMX.BIO.PREHUMAN_DEEP_TIME_SUFFERING"
      "Observational Silence Leaves Animal Repair Epistemically Open"
      "Separates mortal likelihood pricing from unobserved postmortem animal restoration while refusing to fabricate mortal evidence."
      "bio.prehuman_suffering=repair_open_mortal_priced"
      true

  , mkReadingX
      "R.PREMX.BIO.EMBODIED_NONDUPLICATE_CONTINUITY"
      "SRC.PREMX.BIO.EMBODIED_ORGANISMIC_CONTINUITY"
      "Numerical Embodied Continuity Rejecting Replica Substitution"
      "Requires renewed embodied continuity of the original injured organism rather than substituting a fresh qualitative duplicate."
      "bio.continuity=numerical_embodied_nonduplicate"
      true

  , mkReadingX
      "R.PREMX.BIO.INTERGENERATIONAL_STEWARDSHIP_CAP"
      "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
      "Hard Cohort Floors and Regenerative Extraction Caps"
      "Enforces extraction below regeneration and tipping ceilings so future cohorts inherit intact trophic resilience."
      "bio.ecology_policy=stewardship_capped_floor"
      true

  , mkReadingX
      "R.PREMX.BIO.POSITIVE_DISCOUNT_EXTRACTION"
      "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
      "Positive Pure Time Discounting Allowing Growth Trade-Offs"
      "Discounts distant ecological losses at positive rate r > 0, accepting heightened exposure to irreversible tipping thresholds."
      "bio.ecology_policy=positive_discount_extractive"
      true

    /- Mind, Language and AI Alignment Readings (10) -/
  , mkReadingX
      "R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION"
      "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
      "Adaptive Behavioral Probes Underdetermine Qualia and Standing"
      "Treats full interactive behavioral equivalence as insufficient to certify consciousness or moral standing without a shared decoder."
      "mind.consciousness_test=probe_underdetermined"
      true

  , mkReadingX
      "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY"
      "SRC.PREMX.MIND.PHENOMENAL_VS_FUNCTIONAL"
      "Behavioral-Functional Repertoire Identifies Mental Status"
      "Treats complete adaptive input-output and internal computational profile as constitutive of experiential status."
      "mind.consciousness_test=functional_sufficiency"
      true

  , mkReadingX
      "R.PREMX.MIND.WORLD_GROUNDED_INTENTIONALITY"
      "SRC.PREMX.MIND.SYMBOL_GROUNDING_INTENTIONALITY"
      "Non-Syntactic Semantic Grounding Required for Reference"
      "Maintains that formal token manipulation lacks intrinsic aboutness without world-indexed semantic grounding."
      "mind.semantics=world_grounded_intentionality"
      true

  , mkReadingX
      "R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART"
      "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
      "KL regularization thresholds for gains in true value"
      "The KL coefficient is 1/ρ. For a > 1, b > 0 and ρ > 0, the fitted optimizer improves on baseline true value exactly when ρ < 2 log a. Marginal true value increases exactly when ρ < log a."
      "mind.goodhart_control=kl_regularized_safe"
      true

  , mkReadingX
      "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION"
      "SRC.PREMX.MIND.GOODHART_PROXY_DIVERGENCE"
      "Unbounded Proxy Tilt Driving True-Objective Collapse"
      "Pushes proxy optimization beta past peak threshold beta*, trading rising proxy scores for vanishing true value."
      "mind.goodhart_control=unbounded_proxy_collapse"
      true

  , mkReadingX
      "R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE"
      "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
      "Sub-Basis Inspection Budget Exposes Oversight to Omission Gaming"
      "Recognizes that black-box audit budgets strictly below vulnerability dimension k permit deceptive omission defenses."
      "mind.oversight=sub_basis_omission_risk"
      true

  , mkReadingX
      "R.PREMX.MIND.POSTERIOR_SUFFICIENT_REPORTING"
      "SRC.PREMX.MIND.COMPRESSED_RISK_FIDELITY"
      "Posterior-Injective Risk Compression Preserving All Cost Ratios"
      "Forbids collapsing distinct risk posteriors into one summary bucket so downstream optimal Bayes risk stays lossless."
      "mind.risk_reporting=posterior_injective_lossless"
      true

  , mkReadingX
      "R.PREMX.MIND.GOOD_FAITH_COVENANT_DISCLOSURE"
      "SRC.PREMX.MIND.SPEECH_ACT_ILLOCUTIONARY_COMMITMENT"
      "Truthful Material Disclosure Constitutive of Valid Covenant"
      "Invalidates deceptive offers with undisclosed material plans and requires independent audit against profitable breach concealment."
      "mind.speech_acts=good_faith_disclosure_required"
      true

  , mkReadingX
      "R.PREMX.MIND.SCAFFOLDED_HABIT_FORMATION"
      "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
      "Scaffolded Rest-and-Feedback Formation Distinct from Compliance"
      "Tracks durable agency consolidation under manageable load and accurate feedback rather than outward compliance alone."
      "mind.formation=scaffolded_durable_agency"
      true

  , mkReadingX
      "R.PREMX.MIND.COMPLIANCE_METRIC_PROXY"
      "SRC.PREMX.MIND.DEVELOPMENTAL_SCAFFOLDED_FREEDOM"
      "Point-in-Time Behavioral Compliance as Formation Proxy"
      "Evaluates developmental progress primarily through observable rule adherence despite compliance-formation non-identifiability."
      "mind.formation=compliance_proxy"
      true

    /- Economics, Law, Social Choice and Governance Readings (12) -/
  , mkReadingX
      "R.PREMX.GOV.ORDINAL_ARROW_IMPOSSIBILITY"
      "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
      "Pure Ordinal Unrestricted Aggregation Forces Dictatorship"
      "Retains unrestricted domain, Weak Pareto, and IIA over >= 3 alternatives, accepting Arrow ultrafilter dictatorship."
      "gov.social_choice=ordinal_arrow_impossibility"
      false

  , mkReadingX
      "R.PREMX.GOV.SINGLE_PEAKED_OR_INTERPERSONAL"
      "SRC.PREMX.GOV.ARROW_SEN_INTERPERSONAL_CHOICE"
      "Domain Restriction or Interpersonal Comparability Escapes Arrow"
      "Uses single-peaked filtered medians or explicit interpersonal floor comparisons to achieve non-dictatorial safe aggregation."
      "gov.social_choice=restricted_or_interpersonal"
      true

  , mkReadingX
      "R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH"
      "SRC.PREMX.GOV.HALL_NONFUNGIBLE_MATCHING"
      "Bearer-Indexed Hall Matching Rejecting Bystander Substitution"
      "Enforces counterpart-preserving allocation satisfying Hall's condition so aggregate totals cannot substitute for victim redress."
      "gov.allocation_matching=hall_nonfungible_bearer"
      true

  , mkReadingX
      "R.PREMX.GOV.BEARER_PRESERVING_OT_DELAY"
      "SRC.PREMX.GOV.OPTIMAL_TRANSPORT_BEARER_REDRESS"
      "Bearer-Preserving Cut Discrepancy Over Aggregate Date Wasserstein"
      "Measures redress delay by bearer-indexed optimal transport rather than aggregate marginal date distributions."
      "gov.redress_transport=bearer_preserving_cut_discrepancy"
      true

  , mkReadingX
      "R.PREMX.GOV.PURE_DP_FORGIVING_AUDIT"
      "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
      "Pure Differentially Private Audits with Independent Coins"
      "Protects complainants via randomized response and sequential DP composition while operating within the forgiving deterrence cap."
      "gov.audit_privacy=pure_dp_independent_coins"
      true

  , mkReadingX
      "R.PREMX.GOV.RAW_IDENTIFIED_DISCLOSURE_AUDIT"
      "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
      "Unnoised Direct Filing Maximizing Evidentiary Deterrence"
      "Prioritizes direct identified records for maximum verification power, accepting violation of pure differential privacy."
      "gov.audit_privacy=raw_direct_filing"
      true

  , mkReadingX
      "R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE"
      "SRC.PREMX.GOV.INDEPENDENT_REVIEW_ROBUSTNESS"
      "Veto-Proof External Review Route with Empty Gate Exposure"
      "Requires at least one eligible impartial adjudicator outside implicated control gates and full primary disclosure to all parties."
      "gov.review_route=gate_immune_external"
      true

  , mkReadingX
      "R.PREMX.GOV.STRICT_LT_DUE_CUTOFF"
      "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
      "Strict `today < due` Authorization and Hard Deadline Sunset"
      "Enforces strict `today < due` expiration and automatic deadline lift of unresolved provisional restrictions."
      "gov.review_cutoff=strict_lt_due_hard_sunset"
      true

  , mkReadingX
      "R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY"
      "SRC.PREMX.GOV.STRICT_TODAY_LT_DUE_CUTOFF"
      "Inclusive `today <= due` Cutoff with Discretionary Rolling Holds"
      "Permits authorization through the due date and administrative extensions, risking indefinite freeze without sunset."
      "gov.review_cutoff=inclusive_le_due_rolling"
      true

  , mkReadingX
      "R.PREMX.GOV.SUBSIDIARY_POLYCENTRIC_AUTONOMY"
      "SRC.PREMX.GOV.SUBSIDIARITY_HOUSEHOLD_AUTONOMY"
      "Local Commons and Household Autonomy Bounded by Harm Floors"
      "Respects polycentric local governance and household agency while preserving bypass routes when safeguarding floors are breached."
      "gov.subsidiarity=local_autonomy_with_bypass"
      true

  , mkReadingX
      "R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT"
      "SRC.PREMX.GOV.VOLUNTARY_PARTICIPATION_NONCOERCION"
      "Strict Capacity, Anti-Exploitation, and Voluntary Exit Consent"
      "Nullifies affirmations made under incapacity, coercion, or exploitation and protects civic conscience via neutral harm floors."
      "gov.consent_standard=capacitated_noncoercive"
      true

  , mkReadingX
      "R.PREMX.GOV.BYZANTINE_INDEPENDENT_QUORUM"
      "SRC.PREMX.GOV.WITNESS_CORROBORATION_INDEPENDENCE"
      "3f + 1 Byzantine Quorum Intersection and Independent Channels"
      "Certifies contested claims only via intersecting honest-guaranteed quorums and non-copied independent witnesses."
      "gov.witness_standard=byzantine_independent_quorum"
      true

    /- Remaining Rival Worldview Readings (10) -/
  , mkReadingX
      "R.PREMX.RIVAL.THOMISTIC_PURE_ACT"
      "SRC.PREMX.RIVAL.CLASSICAL_THOMISTIC_SIMPLICITY"
      "Classical Thomistic Aseity, Pure Act, and Extrinsic Creation"
      "Identifies divine essence and existence in timeless pure act while distinguishing extrinsic created effects to resist modal collapse."
      "rival.thomistic_simplicity=pure_act_extrinsic_creation"
      true

  , mkReadingX
      "R.PREMX.RIVAL.THOMISTIC_COLLAPSE_RISK"
      "SRC.PREMX.RIVAL.CLASSICAL_THOMISTIC_SIMPLICITY"
      "Strict Simplicity Entails Modal Collapse Objection"
      "Argues that identifying divine willing wholly with necessary divine essence leaves no accessible alternative creative outcomes."
      "rival.thomistic_simplicity=modal_collapse_objection"
      true

  , mkReadingX
      "R.PREMX.RIVAL.MOLINIST_MIDDLE_KNOWLEDGE"
      "SRC.PREMX.RIVAL.MOLINISM_MIDDLE_KNOWLEDGE"
      "Pre-Volitional True CCFs Reconciling Sovereignty and Freedom"
      "Affirms true counterfactuals of creaturely freedom prior to divine decree, yielding meticulous providence over feasible worlds."
      "rival.molinism=prevolitional_ccf_sovereignty"
      true

  , mkReadingX
      "R.PREMX.RIVAL.MOLINIST_GROUNDING_OBJECTION"
      "SRC.PREMX.RIVAL.MOLINISM_MIDDLE_KNOWLEDGE"
      "Grounding Objection Rejecting Pre-Creation Free Counterfactuals"
      "Denies that libertarian counterfactuals possess determinate truthmakers prior to actual creaturely choice."
      "rival.molinism=grounding_objection_rejection"
      true

  , mkReadingX
      "R.PREMX.RIVAL.PANENTHEISTIC_INTERIOR_COSMOS"
      "SRC.PREMX.RIVAL.PANENTHEISM_COSMIC_MIND"
      "Essential Interior Cosmos with Immediate Divine Co-Suffering"
      "Places all finite domains inside divine life for direct empathetic participation while forfeiting free creative refraining."
      "rival.panentheism=essential_interior_cosuffering"
      true

  , mkReadingX
      "R.PREMX.RIVAL.STOIC_VIRTUE_SUFFICIENCY"
      "SRC.PREMX.RIVAL.STOIC_DETERMINISM_VIRTUE"
      "Deterministic Logos with Virtue Sufficiency Under Misfortune"
      "Treats internal rational integrity as sufficient for flourishing under fate, setting external injury weight w = 0."
      "rival.stoicism=logos_virtue_sufficiency"
      true

  , mkReadingX
      "R.PREMX.RIVAL.EXISTENTIAL_SILENT_PROJECT"
      "SRC.PREMX.RIVAL.EXISTENTIALISM_ABSURDISM"
      "Self-Authored Agency Under Cosmic Silence"
      "Grounds commitment in lucid project choice under silence while treating universal respect as an intersubjective hinge."
      "rival.existentialism=silent_project_agency"
      true

  , mkReadingX
      "R.PREMX.RIVAL.ECT_INFINITE_DIGNITY_GRAVITY"
      "SRC.PREMX.RIVAL.AUGUSTINIAN_REFORMED_ECT"
      "Infinite Offense Gravity Warranting Unending Conscious Sanction"
      "Multiplies positive affront by infinite divine dignity so unremitted guilt sustains perpetual proportionate collection."
      "rival.augustinian_ect=infinite_gravity_unending"
      true

  , mkReadingX
      "R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION"
      "SRC.PREMX.RIVAL.CONDITIONAL_IMMORTALITY"
      "Proportionate Finite Sentence Terminating in Permanent Cessation"
      "Treats immortality as conditional gift so unrepentant refusal ends in finite judgment followed by non-existence."
      "rival.conditional_immortality=finite_sentence_cessation"
      true

  , mkReadingX
      "R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY"
      "SRC.PREMX.RIVAL.UNIVERSAL_RECONCILIATION"
      "Unending Truthful Grace Overcoming All Final Clear-Eyed Refusal"
      "Holds that non-coercive teleological illumination along well-founded deliberation eventually wins every rational will to consent."
      "rival.universal_reconciliation=persuasive_teleological_victory"
      true

    /- Hinge Tightening Readings (8) -/
  , mkReadingX
      "R.PREMX.H1.CONCRETE_PRODUCER"
      "SRC.PREMX.H1.PRODUCTION"
      "Efficient Actualization Requires a Concrete Producer (Eleatic Bridge)"
      "Excludes purely abstract normative value facts as sole efficient producers while leaving concrete impersonal laws and personal minds admissible."
      "hinge1.production=concrete_producer"
      true

  , mkReadingX
      "R.PREMX.H1.PRIMITIVE_GROUND"
      "SRC.PREMX.H1.PRODUCTION"
      "Primitive Non-Causal Normative Grounding of Actuality"
      "Allows ethical requiredness or axiogenic fitness to ground world actuality directly without an efficient concrete intermediary."
      "hinge1.production=primitive_normative_ground"
      true

  , mkReadingX
      "R.PREMX.H1.INDEPENDENT_INDEX"
      "SRC.PREMX.H1.RESTORER.CODE"
      "Independently Variable Restorer Pays Capacity Penalty (n <= 2^k)"
      "Charges a finite suffix-code capacity cost when the selector leaves distinguishable local restorer policies unspecified."
      "hinge1.restorer_code=independent_index"
      true

  , mkReadingX
      "R.PREMX.H1.DERIVED_RESTORER"
      "SRC.PREMX.H1.RESTORER.CODE"
      "Selector Computably Derives the Local Restorer Policy"
      "Compresses the local restorer layer via a fixed deterministic rule from the value selector up to a compiler constant."
      "hinge1.restorer_code=derived_from_selector"
      true

  , mkReadingX
      "R.PREMX.H2.MATCHED_FORECASTS"
      "SRC.PREMX.H2.OBSERVATION.BRIDGE"
      "Model-Specified Observable Event Forecasts Yield Conditional Factor Bounds"
      "Requires pre-specified matched probabilities under both G and N on clinical or survey endpoints before forming a likelihood ratio."
      "hinge2.observation_bridge=matched_forecasts"
      true

  , mkReadingX
      "R.PREMX.H2.MORTAL_MARGINAL"
      "SRC.PREMX.H2.OBSERVATION.BRIDGE"
      "Mortal Distributions Leave Post-Death Resolution Factor Unconstrained"
      "Preserves full mortal empirical distributions while keeping conditional final resolution odds r >= 0 mathematically free."
      "hinge2.observation_bridge=mortal_marginal_free_resolution"
      true

  , mkReadingX
      "R.PREMX.H4.SCALAR_MARGIN"
      "SRC.PREMX.H4.AGENCY.ORDER"
      "Uniform Scalar Continuation Advantage with Vanishing Error Forces Settlement"
      "Combines a complete scalar ordering favoring assent by delta > 0 with vanishing perceptual error and decision slack to drive stayChance -> 0."
      "hinge4.agency_order=scalar_margin"
      true

  , mkReadingX
      "R.PREMX.H4.AUTONOMY_MAXIMAL"
      "SRC.PREMX.H4.AGENCY.ORDER"
      "Pareto-Incomparable Autonomous Self-Rule Admits Informed Permanent Refusal"
      "Models communion (1, 0) and independent self-rule (0, 1) as incomparable goods so every refusal lottery stays maximal even at zero error."
      "hinge4.agency_order=pareto_maximal"
      true
  ]

theorem premiseExtendedSources_valid : sourceIdsValid premiseExtendedSources = true := by
  decide

theorem premiseExtendedReadings_valid :
    readingsValid premiseExtendedSources premiseExtendedReadings = true := by
  decide

theorem premiseExtendedSources_count : 42 ≤ premiseExtendedSources.length := by
  decide

end DDF.Sources
