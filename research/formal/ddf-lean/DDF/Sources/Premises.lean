import DDF.Sources.Schema

/-!
# Explicit Modeling Premises and Rival Parameter Readings

Standalone registry of explicit philosophical, mathematical, probabilistic,
ethical, and rival-worldview modeling premises entering the DDF formal kernel.
Each `SourceRecord` captures one transparent non-textual premise (`SRC.PREM.*`),
and `premiseReadings` exposes competing interpretive parameter settings
(`R.PREM.*`) so disputed assumptions remain inspectable rather than hidden.
-/

namespace DDF.Sources

namespace InternalPremises1
def mkPremise (id title domain formalRole mathematicalStatement contestabilityNote : String) :
    SourceRecord :=
  { id := id
    title := title
    payload := .premise
      { domain := domain
        formalRole := formalRole
        mathematicalStatement := mathematicalStatement
        contestabilityNote := contestabilityNote } }

def mkReading (readingId sourceId label originalBasis formalParameterTag : String)
    (isContested : Bool) : ReadingOption :=
  { readingId := readingId
    sourceId := sourceId
    label := label
    originalBasis := originalBasis
    formalParameterTag := formalParameterTag
    isContested := isContested }

end InternalPremises1
open InternalPremises1

/-- Canonical registry of 45 explicit modeling premises spanning methodology,
ontology, all five governing hinges, moral allocation and safeguarding, and
core rival worldviews. -/
def premiseSources : List SourceRecord :=
  [ /- Epistemology and Methodology -/
    mkPremise
      "SRC.PREM.BAYES.CONDITIONAL"
      "Finite-History Bayesian Conditioning and Likelihood Ratio Updating"
      "Epistemology and Probability"
      "Governs odds updates across sequentially refined observable histories via BayesFactor and PosteriorOdds in DDF.Foundations.ProbabilityAndBayesianInference."
      "For positive prior odds O_0 and supported sequential observations E_1, ..., E_n under probability measures G and N, posterior odds equal O_0 * prod_{i=1}^n (G(E_i | H_{i-1}) / N(E_i | H_{i-1})), where H_k = inter_{j <= k} E_j and N(H_n) > 0; on a countably infinite discrete space, no uniform probability measure exists."
      "Contested by imprecise-probability frameworks, non-Bayesian confirmation theories, and critics who question assigning sharp likelihoods to historical or metaphysical hypotheses."

  , mkPremise
      "SRC.PREM.MDL.CODE_LENGTH"
      "Prefix-Free Coding Priors and Two-Part Minimum Description Length"
      "Information Theory and Model Selection"
      "Links binary description lengths to dyadic prior weights via the Kraft-McMillan inequality and two-part MDL in DDF.Interop.AlgorithmicInformationAndMDL."
      "For a prefix-free binary codebook with word lengths k_i, sum_i 2^(-k_i) <= 1; assigning codingPrior(k) = 2^(-k) and ideal conditional length -log_2 P(D | H) yields two-part MDL(H, D) = k_H - log_2 P(D | H), so MDL(H_1, D) < MDL(H_2, D) iff BF(H_1 : H_2) > 2^(k_1 - k_2)."
      "Description length depends on the choice of reference specification language; finite additive constants between universal machines can shift rankings on small evidence panels."

  , mkPremise
      "SRC.PREM.SIGNED_CODE_NEUTRALITY"
      "Signed Description-Length Neutrality Between Competing Hypotheses"
      "Information Theory and Model Selection"
      "Generalizes one-sided complexity penalties to arbitrary signed bit differences in SignedCodeLengths (DDF.Hinges.CreatorVsCommissionedAgentHinge) and OriginCode (DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge)."
      "Given independent bit lengths (L_1, L_2) in Nat x Nat with no built-in direction, the prior coding ratio is 2^(L_2) / 2^(L_1); with neutral background evidence and an empty discriminating panel, H_1 leads iff L_1 < L_2, ties iff L_1 = L_2, and trails iff L_2 < L_1."
      "Disputants disagree sharply over which rival hypothesis carries the shorter specification when metaphysical primitives, auxiliary clauses, and historical parameters are counted."

  , mkPremise
      "SRC.PREM.EXACT_HINGE_VARIATION"
      "Exact-Hinge Semantic Underdetermination and Parameter Variation"
      "Formal Methodology and Model Theory"
      "Separates deductive consequences of a shared core from contested hinge premises via ForcedBy, RefutedBy, Underdetermined, and ExactHinge in DDF.Reality.DisputeResolutionEngine."
      "Given a consistent core predicate C and target query Q on a model space M, every pair (C, Q) partitions exclusively into ForcedBy C Q, RefutedBy C Q, or Underdetermined C Q; H is an ExactHinge for (C, Q) iff Underdetermined C Q and forall m, C m -> (H m <-> Q m)."
      "Extensional equivalence on a specified model class certifies semantic independence relative to that class, not causal priority or completeness of the chosen formalization."

  , mkPremise
      "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
      "Latent Common-Source Copying and Non-Monotone Unanimity in Testimony"
      "Formal Epistemology and Historical Inference"
      "Replaces naive independent-witness multiplication with copy-or-redraw mixtures and Frechet dependence bounds in DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony and DDF.Hinges.CreatorVsCommissionedAgentHinge."
      "Under mixture law P_c(all n affirm) = c * p + (1 - c) * p^n with common-copy weight c in (0, 1) and 0 < f < t < 1, the unanimity Bayes factor exceeds t / f for every finite n >= 2, yet strictly decreases past a finite N and converges back to t / f as n -> infinity because posterior copying weight tends to 1."
      "Whether witnesses share a latent source, and what copying rate c governs a historical dossier, are empirical and textual judgments external to the likelihood algebra."

  , mkPremise
      "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
      "Common-Knowledge Disagreement Bounded by Prior Wasserstein Distance"
      "Epistemic Logic and Optimal Transport"
      "Quantifies rational disagreement under heterogeneous priors and bounded report tolerances via finite Kantorovich-Rubinstein duality in DDF.FrontierDiscovery.AumannWassersteinDisagreementBound."
      "If two agents with positive priors mu, nu and partitions P, Q have common knowledge at world w that their private conditional expectations of a 1-Lipschitz score h lie within e_1, e_2 of public reports p, q, then |p - q| <= e_1 + W_1(mu_{meet(P,Q), w}, nu_{meet(P,Q), w}) + e_2; equal priors and zero error force p = q."
      "Applies only when agents share the state space, update by exact conditioning, and hold common knowledge of posteriors; real epistemic disputes often violate common-prior or common-partition idealizations."

    /- Ontology, Modal Logic and Ground -/
  , mkPremise
      "SRC.PREM.CONTINGENCY_GROUND"
      "Well-Founded Sustenance and Grounding Adequacy for Contingent Beings"
      "Metaphysics and Ontology"
      "Establishes existence of a self-existent ground from well-foundedness and explanatory adequacy in DDF.Reality.GroundAndContingency."
      "In a GroundingFrame (actual, existsAt, sustains) satisfying GroundingAdequacy (every actual contingent depends on some ground, and sustenance transmits existence across all worlds), if x is accessible under sustains and contingent at actual, then there exists g with SelfExistentGround g (exists at all worlds and depends on nothing) and TransGen sustains g x."
      "Contested by defenders of brute contingent facts, infinite grounding regresses without a foundation, or coherentist mutual-dependence ontologies that reject WellFounded sustains."

  , mkPremise
      "SRC.PREM.MODAL_COLLAPSE_BARRIER"
      "Modal Collapse Taxonomy and Creative Freedom Barrier (L0 to L4)"
      "Modal Metaphysics"
      "Classifies five strengths of necessity from full creative freedom L0 to global modal collapse L4 in DDF.Meta.ModalCollapseMasterTaxonomy and DDF.Rivals.ClassicalThomisticSimplicity."
      "In a CreationModel (frame, population), global collapse L4 (forall P, P subset box P) entails fixed actual population L3, which excludes mixed contingency L1 and creative freedom L0 (accessible empty creation plus two distinct nonempty creations); escaping collapse requires genuinely distinct accessible outcomes of creative agency."
      "Classical simplicity proponents and libertarian creationists dispute whether divine simplicity entails L4 or whether extrinsic denomination and mixed-act models preserve L0."

  , mkPremise
      "SRC.PREM.TRINITARIAN_RELATIONAL_CONSISTENCY"
      "Logical Consistency of Indivisible Essence with Three Origin-Distinguished Persons"
      "Philosophical Theology and Relational Ontology"
      "Models one atomic essence borne by three poles distinguished strictly by irreflexive generation and procession relations in DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy."
      "There exists a finite relational model with a unique Essence whose extent is an atom in Set Bool, exactly three pairwise-distinct poles (P1, P2, P3) all bearing that essence, an acyclic OriginDiagram of generation and procession, and a symmetric off-diagonal Communion relation (Communion p q <-> p != q) yielding internal reciprocal love without requiring creatures."
      "A finite structural model proves formal consistency of the relational schema, not its actuality; strict unitarian and social-trinitarian critics contest how essence-sharing maps to metaphysical individuation."

  , mkPremise
      "SRC.PREM.CROSS_DEATH_RESTORATION_POWER"
      "Cross-Death Restoration Power Outside Mortality-Closed Physical Menus"
      "Philosophy of Redress and Persistence"
      "Formalizes why effective victim redress after an unhealed death lies outside any physical menu closed under terminal mortality in DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge."
      "If every history w in a physical menu satisfies DiesUnhealed loss injury death (injured from injury to death, then permanently absent), then {w | physical w and RepairedFrom w loss injury} = empty; enacting a postmortem ReceiptOf at k > death requires a ReturnPower matching the original victim to a unique late stage outside the mortal menu."
      "Naturalist and mortalist frameworks reject the metaphysical possibility of cross-death restoration and either deny universal redress or redefine moral settlement within finite lifespans."

  , mkPremise
      "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
      "Numerical Bearer Continuity Across Temporal Gaps via Partial Matchings"
      "Metaphysics of Personal Identity"
      "Separates numerical persistence from qualitative duplication using Setoid quotients and split-free, fusion-free PartialMatching in DDF.Reality.TimeCausationAndPersistence and DDF.TwelveLives."
      "In a PersistenceModel (date, identity, separates), accountability transports across stages iff SameBearer holds (Quotient.mk s = Quotient.mk t); across a temporal disruption gap, a PartialMatching satisfying noSplit and noFusion guarantees at most one returning late stage qualifies as the original bearer, excluding qualitative duplicates."
      "Psychological-continuity, closest-continuer, and reductionist process theories contest whether numerical identity requires an irreducible non-branching bearer relation rather than qualitative similarity or causal stream continuity."

    /- Governing Hinge 1: Personal Fidelity vs Axiarchic Selection -/
  , mkPremise
      "SRC.PREM.H1.SOURCE_OWNERSHIP"
      "Hinge 1: Ultimate-Source Voice Ownership in Historical Dialogue"
      "Governing Hinge 1 (Personal Fidelity vs Axiarchic Selection)"
      "Separates attribution of an utterance archive to the ultimate source (owner v = none) from attribution to a local speaker (owner v = some c) in DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge."
      "In Dialogue (owner, uttered), if owner assigns no voice to the ultimate source (forall v, owner v != none), then Promised, Covenant, Testified, and OwesAt all fail for the ultimate source; conversely, every archive with a source pledge has an observationally identical reading with a local speaker making that pledge."
      "Because the raw utterance archive alone never identifies ultimate authorship, attributing a historical promise to the ultimate source requires external provenance or prior-weighting premises."

  , mkPremise
      "SRC.PREM.H1.IMPERSONAL_AXIARCHIC_SELECTOR"
      "Hinge 1: Value-Maximizing Impersonal Axiarchic Selection Without a Restorer"
      "Governing Hinge 1 (Personal Fidelity vs Axiarchic Selection)"
      "Formulates the agentless axiarchic rival where a preorder over feasible histories selects restoration without personal performance in DDF.Rivals.AxiarchicImpersonalism and DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge."
      "AxiarchicPrinciple feasible V actual states feasible actual and forall w, feasible w -> V w <= V actual; on a fair menu containing a restored continuation, recoveryValue uniquely maximizes at the restored stage and yields the same trajectory and archive, yet no voice performs and any local pledge remains permanently undischarged."
      "Critics dispute whether an impersonal value principle can explain concrete feasibility menus or instantiate cross-death continuations without implicitly relying on personal agency."

  , mkPremise
      "SRC.PREM.H1.LOCAL_RESTORER_RIVAL"
      "Hinge 1: Fair-Menu Axiarchy with a Local Cross-Death Restorer"
      "Governing Hinge 1 (Personal Fidelity vs Axiarchic Selection)"
      "Constructs the stronger impersonal rival in FairMenu where a local speaker possesses ReturnPower and discharges its own pledge under an identical observed record."
      "When a local voice holds canRestore and the menu is fixed prior to voice attribution, FairMenu yields AxiarchicPrinciple feasible recoveryValue restored, identical (History x Archive) records for personal and impersonal dialogues, and KeepsPledge for the local speaker while the ultimate source makes no promise."
      "The credibility of a non-ultimate local agent holding cross-death restoration power is strongly contested on both metaphysical parsimony and empirical grounds."

  , mkPremise
      "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
      "Hinge 1: Calibrated Provenance Trace Likelihoods and Origin Coding Threshold"
      "Governing Hinge 1 (Personal Fidelity vs Axiarchic Selection)"
      "Determines posterior sourceOdds between ultimate-source and local-speaker origination using TraceCalibration and OriginCode in DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge."
      "With interior calibration rates (hit, falseAlarm) in (0, 1)^2 and independent traces over tested panel D, sourceOdds = recordFactor * traceFactor * 2^(localBits) / 2^(sourceBits); a local-origination trace lowers source odds iff falseAlarm < hit, and under SharedRecord one trace suffices to realize any positive target odds."
      "Both the calibration rates (hit, falseAlarm) and conditional independence across historical provenance traces are external investigative inputs rather than theorem-derived constants."

    /- Governing Hinge 2: Evidential Horrors and Delayed Encounter -/
  , mkPremise
      "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
      "Hinge 2: Evidential Cost of Severe Injury and Delay Even in Resolved Histories"
      "Governing Hinge 2 (Evidential Horrors and Delayed Encounter)"
      "Proves that moral permissibility, internal defeat, and full delay accounting do not erase the Bayesian likelihood cost of observed delay-and-injury pairs in DDF.Hinges.EvidentialHorrorAndHiddennessHinge."
      "On DelayInjuryForecast where G and N match marginals for delay = 3 and severe injury but differ in joint incidence (G(3, true) = 1/4 vs N(3, true) = 1/2), a fully resolved episode still incurs recordFactor = 1/2, strictly lowering every positive prior odds, and any discriminating missed-search factor q in (0, 1) multiplies odds further to prior * (q / 2)."
      "The exact joint probability assigned to horrific injury paired with delayed encounter under theism versus naturalism is the core contested quantity in evidential arguments from evil."

  , mkPremise
      "SRC.PREM.H2.OBSERVED_RESOLUTION_GAIN"
      "Hinge 2: Conditional Likelihood Gain of an Observed Resolution Event"
      "Governing Hinge 2 (Evidential Horrors and Delayed Encounter)"
      "Establishes the exact threshold for an observed later resolution to offset an earlier cost factor on a common probability space in DDF.Hinges.EvidentialHorrorAndHiddennessHinge."
      "On a common sample space (Omega, G, N) with N(cost inter resolved) > 0 and G(cost) > 0, likelihoodRatio(cost inter resolved) = likelihoodRatio(cost) * stepRatio(cost, resolved); the joint ratio reaches at least 1 iff stepRatio(cost, resolved) >= N(cost) / G(cost)."
      "Applies only when a resolution event is actually observed and priced in the shared sample space; unobserved future resolutions do not alter the likelihood ratio of the present record."

  , mkPremise
      "SRC.PREM.H2.SIGHTING_MISS_BALANCE"
      "Hinge 2: Conservation Law Linking Sighting Value and Noseeum Miss Cost"
      "Governing Hinge 2 (Evidential Horrors and Delayed Encounter)"
      "Couples the Bayes factor of detecting a justifying reason (sightingBF) with the Bayes factor of failing to detect one (noseeumBF) in DDF.Hinges.EvidentialHorrorAndHiddennessHinge."
      "For DetectionForecast (underG, underN) with 0 < underN < 1, underN * sightingBF + (1 - underN) * noseeumBF = 1; hence noseeumBF = 1 iff sightingBF = 1, and noseeumBF < 1 iff 1 < sightingBF."
      "Skeptical theists who drive noseeumBF to 1 to neutralize missed reasons automatically forfeit evidential gain from claimed sightings, while evidentialists debate the realistic detection gap underG - underN."

  , mkPremise
      "SRC.PREM.H2.DELAYED_ENCOUNTER_POLICY"
      "Hinge 2: Period-by-Period Warrant Accounting for Deprived Seeking and Willing Nonbelief"
      "Governing Hinge 2 (Evidential Horrors and Delayed Encounter)"
      "Separates active-search deprivation (hiddenCost) from capable willing nonbelief (willingNonbeliefSlots) and requires warranted grounds for every deprived slot before review in DDF.Hinges.EvidentialHorrorAndHiddennessHinge."
      "A later joyful encounter at t_2 > t_1 leaves hiddenCost on [t_0, t_1) unchanged; DelayAccount.AccountsFor requires reporting every deprived slot in [start, stop) with an independently warranted ground, so a single ungrounded slot refutes the account, and unheard nonseekers can accumulate full willingNonbeliefSlots while hiddenCost remains 0."
      "Critics dispute what counts as an adequate warranting ground for delayed access (such as confidentiality or developmental readiness) and whether willing nonbelief requires prior awareness of the question."

    /- Governing Hinge 3: Creator Self-Revelation vs Commissioned Agent -/
  , mkPremise
      "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
      "Hinge 3: Prerogative Bayes Factor Threshold for Self-Revelation Over Commissioned Agency"
      "Governing Hinge 3 (Creator Self-Revelation vs Commissioned Agent)"
      "Characterizes when independent or correlated reports of non-delegable divine prerogatives overcome a complexity penalty in DDF.Hinges.CreatorVsCommissionedAgentHinge."
      "Under SharedEvidence (equal cosmology and vindication likelihoods under H_creator and H_agent) and extra bit penalty K.extraBits > 0, creatorOdds = prerogativeBF / 2^(K.extraBits), so H_creator uniquely wins iff prerogativeBF > 2^(K.extraBits) iff MDL(H_creator, D) < MDL(H_agent, D)."
      "Evaluating prerogativeBF depends on disputed historical judgments regarding which prerogatives were claimed, whether witnesses were independent, and how strongly a commissioned-agent hypothesis can accommodate elevated prophetic language."

  , mkPremise
      "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
      "Hinge 3: Commissioned Human Agent Steelman with Shared Cosmology and Vindication"
      "Governing Hinge 3 (Creator Self-Revelation vs Commissioned Agent)"
      "Defines the rival H_agent reading sharing personal Creator commitment and historical vindication while excluding incarnate identity in DDF.Hinges.CreatorVsCommissionedAgentHinge and DDF.Rivals.IslamicClassicalKalamAndTawhid."
      "Both H_agent and H_creator include Commitment.personalCreator and can assign identical probabilities to cosmology and historical vindication (BF_cosmo = 1, BF_miracle = 1); with no discriminating prerogative reports (tested = empty), creatorOdds = 1 / 2^(K.extraBits) < 1 and H_agent uniquely wins."
      "Theologians debate whether vindication of a bearer who claims divine prerogatives truly has equal likelihood under commissioned agency or already shifts BF_miracle."

  , mkPremise
      "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
      "Hinge 3: Signed Complexity-Bit Comparison Without Forced Incarnation Penalty"
      "Governing Hinge 3 (Creator Self-Revelation vs Commissioned Agent)"
      "Parameterizes the prior complexity trade-off via SignedCodeLengths (creatorBits, agentBits) in DDF.Hinges.CreatorVsCommissionedAgentHinge."
      "For arbitrary lengths (L_creator, L_agent), signedOdds = BF_cosmo * BF_miracle * prerogativeBF * 2^(L_agent) / 2^(L_creator); equal lengths (L_creator = L_agent) leave posterior odds equal to the raw likelihood ratio, whereas conceding L_creator = L_agent + extraBits recovers the conservative steelman."
      "Classical unitarian rivals view incarnation as strictly higher complexity (extraBits > 0), whereas Trinitarian theologians argue relational self-gift avoids ad hoc auxiliary barriers to divine nearness."

    /- Governing Hinge 4: Free Refusal vs Restorative Grace -/
  , mkPremise
      "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
      "Hinge 4: Voluntary-Only Seal Assessment Policy for Terminal Cessation"
      "Governing Hinge 4 (Free Refusal vs Restorative Grace)"
      "Requires every effective binding seal to satisfy uncoerced, competent, and informed assessment criteria via HonorsOnlyVoluntarySeals in DDF.Hinges.FreeRefusalVsRestorativeGraceHinge."
      "SharedCore alone allows coerced, incompetent, or uninformed seals to terminate a life; adding HonorsOnlyVoluntarySeals yields ExactHinge AssessedCore ConditionalCessation VoluntarySelfSealing, making cessation hold iff some creature executes an uncoerced, competent, irreversibility-informed seal."
      "Whether any finite creature can simultaneously possess full clarity of the supreme good and full competence to choose permanent cessation is a central philosophical point of contention."

  , mkPremise
      "SRC.PREM.H4.FINITE_RESISTANCE_CAP"
      "Hinge 4: Uniform Stay-Chance Cap and Finite Resistance Under Lasting Clarity"
      "Governing Hinge 4 (Free Refusal vs Restorative Grace)"
      "Connects universal reconciliation to finite resistance bounds and uniform sub-unit stay-chance caps in DDF.Hinges.FreeRefusalVsRestorativeGraceHinge."
      "Under SharedCore, UniversalReconciliation <-> FiniteResistanceUnderLastingClarity <-> (not PermanentSelfSealing and not EndlessDeliberation); probabilistically, if stayChance(t) <= c < 1 at every occasion t, then P(Unsettled) <= lim c^n = 0, and if no invitation permits sealing then P(not Reconciled) = 0."
      "Defenders of libertarian persistence contest whether rational clarity imposes a uniform upper bound c < 1 on the chance of remaining unsettled across all future occasions."

  , mkPremise
      "SRC.PREM.H4.HARDENING_CLOSES_ASSENT"
      "Hinge 4: Cumulative Character Hardening Eliminating Future Assent Without a Seal"
      "Governing Hinge 4 (Free Refusal vs Restorative Grace)"
      "Demonstrates how removing OpenFuturesStayAvailable via HardensAfter breaks the equivalence between binding refusal and explicit free sealing in DDF.Hinges.FreeRefusalVsRestorativeGraceHinge."
      "Under HardensAfter(limit + 1), a creature that declines every invitation in full light without sealing satisfies BindingRefusalWithin at occasion t iff limit <= t; it remains alive and invited, yet no continuation available to it reaches communion, refuting OpenFuturesStayAvailable."
      "Moral psychologists and theologians disagree on whether finite creatures can irreversibly calcify their own will under sustained clear light or whether divine persuasion can always reopen responsiveness."

  , mkPremise
      "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
      "Hinge 4: Unbounded Deliberation and Alternating Refusal Breaking the Finality Binary"
      "Governing Hinge 4 (Free Refusal vs Restorative Grace)"
      "Establishes the exact trilemma (communion, cessation, deliberation) and shows finite records cannot decide ultimate fate in DDF.Hinges.FreeRefusalVsRestorativeGraceHinge."
      "Every Life realizes a unique Fate in {communion, cessation, deliberation}; an oscillating life alternating decline and deliberate satisfies SharedCore while refuting both UniversalReconciliation and ConditionalCessation, and no classifier on any finite prefix (d + 1 replies) recovers Fate."
      "Some eschatological models exclude endless deliberation by positing a finite judgment deadline or an inevitable psychological convergence toward either assent or finality."

    /- Governing Hinge 5: Pre-Human Animal Pain and Full Mortal Hiddenness -/
  , mkPremise
      "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
      "Hinge 5: Uniform Selective-Prevention Incidence Cap Driving Likelihood Collapse"
      "Governing Hinge 5 (Pre-Human Animal Pain and Full Mortal Hiddenness)"
      "Formalizes the evidential collapse of selective-prevention design forecasts across growing panels of pre-human post-protective pain in DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness."
      "For a PainPanel of matched pre-human post-protective incapacitating-pain windows, if stepRatio(design, biology) <= c < 1 on every supported prefix, then likelihoodRatio(history n) <= c^n -> 0 as n -> infinity."
      "The collapse theorem holds only for design hypotheses that commit to a uniform strict prevention cap c < 1 at every episode; hypotheses allowing regular natural-law order reject the uniform cap."

  , mkPremise
      "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
      "Hinge 5: Positive Non-Selective Reserve Weight Flooring Likelihood Ratios"
      "Governing Hinge 5 (Pre-Human Animal Pain and Full Mortal Hiddenness)"
      "Proves that mixing a rival-matching non-selective policy with positive weight w strictly bounds the likelihood ratio below by w and blocks asymptotic collapse in DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness."
      "For reservedForecast(nu, other, w) = w * nu + (1 - w) * other with w in (0, 1], likelihoodRatio = w + (1 - w) * likelihoodRatio(other, nu) >= w on every supported event; along a PainPanel where other obeys a cap c < 1, the joint ratio converges exactly to w > 0, and every MortalStudy completed record stays bounded below by w."
      "Reserving weight w > 0 avoids asymptotic collapse only at the cost of conceding a bounded evidential penalty of at least w and explaining why a personal Creator would adopt a non-selective policy matching biological or hiddenness baselines."

  , mkPremise
      "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"
      "Hinge 5: Marginal Invariance of Mortal Likelihood Ratios Under Unobserved Postmortem Extensions"
      "Governing Hinge 5 (Pre-Human Animal Pain and Full Mortal Hiddenness)"
      "Proves via product-kernel marginalization that postmortem restoration or encounter hypotheses leave archived mortal likelihood ratios invariant unless observed in DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness."
      "For any Markov kernels later_mu, later_nu extending probability measures mu, nu on mortal records, (mu compProd later_mu)(fst^-1(E)) / (nu compProd later_nu)(fst^-1(E)) = mu(E) / nu(E) for every measurable mortal event E (both PainPanel histories and MortalStudy completed records); only observing the postmortem coordinate multiplies mass by its conditional probability q."
      "While postmortem continuity can address moral redress requirements, it cannot by itself repair an unfavorable mortal likelihood ratio unless linked to observable predictions inside the mortal record."

    /- Moral Allocation, Redress, AI and Safeguarding -/
  , mkPremise
      "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
      "Bearer-Indexed Non-Fungible Floor and Victim-Directed Redress"
      "Ethics, Welfare Allocation, and Justice"
      "Formalizes individual protection floors and recipient-specific redress requirements in DDF.Foundations.ResourceAllocationAndFairness, DDF.Reality.GoodPrivationAndSuffering, and DDF.Reality.JusticeRedressAndFinality."
      "FloorOn s floor amount requires forall i in s, floor <= amount i; EffectiveRedress requires condemning the wrong, addressing the deprivation, reaching the actual injured victim in a receivable state, and restoring agency, so redistributing arbitrary surplus to bystanders cannot certify InternalDefeat."
      "Contested by pure maximizing consequentialists who permit violating an individual floor when aggregate welfare gains are sufficiently large."

  , mkPremise
      "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
      "Cardinal Interpersonal Aggregation and Unrestricted Total-Welfare Maximization"
      "Ethics and Social Choice"
      "Models the rival utilitarian aggregation premise where equal cardinal changes carry equal weight across bearers in DDF.Rivals.TotalUtilitarianismAndLongtermism."
      "With cardinal interpersonally comparable utilities u_i and total welfare W = sum_i u_i over finite populations of unbounded size, no unrestricted total-maximizing rule preserves a strict per-bearer floor (no_unrestricted_total_with_floor), and victim-specific redress does not factor through the aggregate total (redress_does_not_factor_through_total)."
      "Utilitarians contend that non-fungible floors invite paralysis under catastrophic trade-offs, while deontologists and contractualists reject sacrificing an innocent bearer for aggregate surplus."

  , mkPremise
      "SRC.PREM.STRENGTHENED_SAFEGUARDING"
      "Strengthened Institutional Safeguarding Beyond Static Twelve-Contract Compliance"
      "Institutional Governance and Safeguarding"
      "Adds non-ignoring participation, non-withholding restoration of cleared privileges, and bounded-review expiration to the twelve baseline contracts in DDF.Meta.SafeguardingFormalVerificationSuite."
      "StrengthenedSuite(p, step, deadline) conjoins AllTwelve(p), NonIgnoringParticipation(p.engage), NonWithholdingRestoration(p.grant), and BoundedReview(p, step, deadline); a silentRefusal protocol passes AllTwelve yet violates participation and restoration, and a timely-reviewing freeze rule violates bounded deadline release."
      "Institutions may debate exact review deadlines, evidence thresholds, and resource allocation mechanics, though the formal separation shows static checklist compliance alone fails against silent-refusal failure modes."

  , mkPremise
      "SRC.PREM.COALITION_WHISTLEBLOWING"
      "Coalition-Resistant Whistleblowing Escrow and Verification Frontier"
      "Mechanism Design and Institutional Accountability"
      "Characterizes exact escrow, penalty, and verification-accuracy thresholds required to incentivize truthful individual reports while deterring coordinated false filings in DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk."
      "For verifier accuracy q, retaliation R, false-report penalty F, coalition size k > 0, and shared disruption benefit D > 0, a budget-balanced truthful escrow exists iff q * (D / k) < q^2 * F - (1 - q) * R, equivalently F > (1 - q) * R / q^2 + (D / k) / q."
      "Real organizations face asymmetric information about disruption gain D, non-monetary retaliation R, and imperfect verifier independence that may shift feasible operating regions."

  , mkPremise
      "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
      "Behavioral Underdetermination of Consciousness, Moral Standing, and Culpability in AI"
      "Philosophy of Mind and Artificial Agency"
      "Proves that complete public benchmark performance and technical profiles fail to determine experience, pain, moral standing, personhood, culpability, or receipt of grace in DDF.MindAIAndLanguage and DDF.Reality.MindModelAndArtificialAgency."
      "There exist Candidate models sharing an identical StrongCapability technical profile that disagree on experience, pain, standing, personhood, and culpability, so DeterminedByTechnicalProfile fails for all five predicates (full_behavior_does_not_identify_status), and no technical criterion identifies grace receipt; furthermore, weight duplication defeats weight-only non-replaceability."
      "Strict behaviorists and strong computational functionalists contest the separation between complete input-output or causal profiles and experiential or moral status."

  , mkPremise
      "SRC.PREM.FORGIVING_DP_DETERRENCE"
      "Differentially Private Public Audits with One-Period Forgiving Deterrence Frontier"
      "Game Theory, Privacy, and Restorative Accountability"
      "Establishes the sharp supremum of sustainable breach temptations under pure differential privacy and false-alarm caps in DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier."
      "In a symmetric trust game with reward R > punishment P, discount rate d, pure privacy ratio s >= 1, and compliance false-alarm cap a in [0, 1], the supremum of one-period forgiving-PPE sustainable temptations is d * (R - P) * (s - 1) * r / (1 + d * r) where r = min(a, 1 / (s + 1)); at perfect privacy (s = 1) only zero gain is sustainable."
      "Multi-period punishment regimes, non-binary audit signals, or relaxed (epsilon, delta)-privacy relaxations can shift the frontier, while ethical governance balances privacy against deterrence capacity."

    /- Core Rival Worldview Premises -/
  , mkPremise
      "SRC.PREM.RIVAL.REDUCTIVE_PHYSICALISM"
      "Rival Worldview Premise: Reductive and Functionalist Physicalism"
      "Comparative Worldviews (DDF.Rivals.ReductivePhysicalism)"
      "Fixes a single physical primitive substance kind, closed physical transition laws, and functional realization across the comparative arena."
      "SinglePhysicalSubstance restricts the primitive inventory to {physical}; within this frame, grounding terminates in a brute foundation or infinite regress (foundation_brute_or_regress), experiential polarity allows inversion under fixed functional roles (inversion_with_realized_poles), and aggregate totals cannot certify individual victim redress (aggregate_cannot_certify_redress)."
      "Physicalists prioritize ontological parsimony and empirical causal closure, while critics challenge brute contingency, phenomenal consciousness, and bearer-specific redress."

  , mkPremise
      "SRC.PREM.RIVAL.NATURALISTIC_MORAL_REALISM"
      "Rival Worldview Premise: Secular Non-Theistic Moral Realism"
      "Comparative Worldviews (DDF.Rivals.NaturalisticMoralRealism)"
      "Grounds decisive objective moral obligations and dignity floors without divine existence, public consensus, or evolutionary fitness premises."
      "Objective normative principles hold independently of theistic or consensus premises (naturalistic_ground_for_principle) and establish an enforceable per-bearer dignity floor (dignity_floor), while actual victim redress remains contingent on concrete causal delivery (redress_depends_on_delivery)."
      "Defenders emphasize autonomy of moral truth from theology; critics press evolutionary debunking challenges and the gap between normative obligation and guaranteed post-injury redress."

  , mkPremise
      "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
      "Rival Worldview Premise: Kantian Deontology, Kingdom of Ends, and Practical Postulates"
      "Comparative Worldviews (DDF.Rivals.KantianDeontologyAndMoralPostulates)"
      "Enforces universalizable maxims, non-instrumentalization of persons, and proportionality of happiness to virtue as a practical postulate."
      "Universalized respect rules out sacrificing any bearer even for strict aggregate gain (strict_gain_still_rules_out_sacrifice); practical duty toward the Highest Good pairs positive proportionality of happiness to virtue with a possibility premise, while moral pardon and renewal witness unresolved past debt beyond later dutiful compliance (pardon_and_renewal_witness)."
      "Contested over the scope of moral constituency, whether practical postulates justify metaphysical commitment, and how later dutiful action addresses historical moral deficits."

  , mkPremise
      "SRC.PREM.RIVAL.RAWLSIAN_CONTRACTUALISM"
      "Rival Worldview Premise: Rawlsian Justice as Fairness and Scanlonian Contractualism"
      "Comparative Worldviews (DDF.Rivals.RawlsianContractualismAndScanlon)"
      "Evaluates institutions behind a veil of ignorance via maximin or leximin primary-goods indices and bilateral justifiable complaints."
      "Maximizing the worst-off position separates individual protection from utilitarian sacrifice (sacrifice_separation), yet fair institutional continuations alone separate procedural fairness from actual delivery of victim-specific redress (fair_continuations_separate_redress), yielding the same eight-axis support signature as total utilitarianism in the twenty-worldview arena."
      "Debated regarding whether risk aversion (maximin) is uniquely rational behind the veil of ignorance and how contractualism handles non-reciprocity, past victims, and metaphysical grounding."

  , mkPremise
      "SRC.PREM.RIVAL.ISLAMIC_TAWHID_KALAM"
      "Rival Worldview Premise: Classical Islamic Kalam, Strict Tawhid, and Prophetic Vindication"
      "Comparative Worldviews (DDF.Rivals.IslamicClassicalKalamAndTawhid)"
      "Models temporal origination by a transcendent free personal Creator, strict divine unity excluding incarnation, and final judicial settlement."
      "A timeless free Creator originates the cosmic temporal boundary (realized_free_tawhid), vindicates commissioned prophetic messengers while reserving divine prerogatives (realized_prerogative_evidence), and executes a unique final settlement fixing sanction and scalar restoration (unique_final_settlement)."
      "Directly engages Hinge 3 against incarnational self-revelation, contesting complexity-bit assignments, interpretation of prophetic prerogative reports, and relational ontology."

  , mkPremise
      "SRC.PREM.RIVAL.NONDUALISM_ANATTA"
      "Rival Worldview Premise: Non-Dual Awareness (Advaita) and Process Non-Self (Anatta)"
      "Comparative Worldviews (DDF.Rivals.NonDualismAndAnatta)"
      "Models either unified ultimate awareness across empirical perspectives (Advaita) or conditioned process aggregates without permanent self-substance (Anatta)."
      "Joint empirical dynamics can factor through one ultimate awareness (joint_dynamics_with_one_awareness), ego-clinging premiums cease when self-grasping ends (ego_premium_ends_iff), yet non-fungible horror isolates what is lost if conventional bearer distinctions are erased before victim-specific redress (nonfungible_horror)."
      "Advaita and Anatta diverge sharply on whether ultimate awareness is a permanent ground, and both face objections concerning personal accountability and non-fungible victim identity."

  , mkPremise
      "SRC.PREM.RIVAL.THERAVADA_KARMA"
      "Rival Worldview Premise: Theravada Intentional Karma, Rebirth Streams, and Dependent Origination"
      "Comparative Worldviews (DDF.Rivals.TheravadaKarmaAndRebirth)"
      "Tracks intentional volition (cetana), two-channel karmic seed ripening across linked rebirth streams, and cessation of renewed birth."
      "Causal streams carry intentional dispositions whose volitional quality alters the ripening profile (intention_changes_profile), final lives receive accumulated fruit before cessation (final_life_receives_fruit), and karmic settlement separates impersonal seed maturation from interpersonal victim-directed redress (settlement_and_personal_outcomes)."
      "Contested regarding cross-life continuity without a permanent bearer, moral hazard of inferring past fault from present injury (explicitly excluded by the model), and interpersonal forgiveness."

  , mkPremise
      "SRC.PREM.RIVAL.OPEN_PROCESS_THEISM"
      "Rival Worldview Premise: Open Theism and Process Persuasive Metaphysics"
      "Comparative Worldviews (DDF.Rivals.OpenAndProcessTheism)"
      "Treats the future as genuinely open at every date with persuasive rather than coercive divine appeals and contingent final outcomes."
      "Creative capacity grounding is characterized by ground_of_creativity_iff, creaturely choices preserve branching continuations at every date (open_at_every_date), and guaranteed eschatological triumph holds iff persuasion cannot be perpetually refused (guaranteed_triumph_iff)."
      "Strengths include libertarian freedom and avoiding divine determinism of evil; critics question whether purely persuasive power can guarantee final victim redress or sustain grounding adequacy."

  , mkPremise
      "SRC.PREM.RIVAL.SIMULATIONISM"
      "Rival Worldview Premise: Computational Functionalism and the Simulation Hypothesis"
      "Comparative Worldviews (DDF.Rivals.SimulationAndComputationalism)"
      "Models physical reality as an executed computation on a programmable host while testing grounding termination and phenomenal valence."
      "A finite or recursive stack of simulations can terminate in a contingent host substrate rather than a necessary ground (terminal_host_can_be_contingent), and syntactic execution of state transitions underdetermines felt phenomenal valence (syntactic_execution_valence_gap)."
      "Simulation arguments depend heavily on substrate-independence and observer-sampling priors, and leave the ultimate ground of the base host and objective moral normativity unresolved."

  , mkPremise
      "SRC.PREM.RIVAL.COGNITIVE_DEBUNKING"
      "Rival Worldview Premise: Evolutionary and Cognitive Debunking of Religious Belief"
      "Comparative Worldviews (DDF.Rivals.CognitiveDebunkingOfReligion)"
      "Models belief-forming causal histories whose incentives decouple endorsement from truth tracking in DDF.Rivals.CognitiveDebunkingOfReligion."
      "Separating truth-insensitive endorsement incentives from evidential discrimination yields explicit probability models where learning the causal origin of a religious witness strictly lowers the posterior odds of its content (learning_origin_undercuts_witness)."
      "Whether cognitive origin undermines justification depends on actual likelihood ratios P(origin | true) vs P(origin | false); overly broad debunking premises risk self-undermining parity with secular moral and scientific cognition."
  ]

/-- Competing interpretive parameter choices (`R.PREM.*`) linked to explicit
modeling premises in `premiseSources`. -/
def premiseReadings : List ReadingOption :=
  [ /- Epistemology and Methodology -/
    mkReading
      "R.PREM.EPIST.SHARP_BAYES"
      "SRC.PREM.BAYES.CONDITIONAL"
      "Sharp Bayesian Likelihood Ratio Updating"
      "Assigns point-valued probability measures G and N and updates odds multiplicatively across sequential histories."
      "epist.bayesian_mode=sharp_point_odds"
      true

  , mkReading
      "R.PREM.EPIST.IMPRECISE_CREDAL"
      "SRC.PREM.BAYES.CONDITIONAL"
      "Imprecise Credal Family Bounds"
      "Replaces single sharp forecasts with families of probability distributions evaluated at worst-case endpoints."
      "epist.bayesian_mode=imprecise_family_envelope"
      true

  , mkReading
      "R.PREM.EPIST.INDEPENDENT_WITNESSES"
      "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
      "Independent Witness Product Law (c = 0)"
      "Sets latent common-source copying weight c = 0 so affirmative reports multiply as (t / f)^n."
      "epist.testimony_copy_rate=zero_independent"
      true

  , mkReading
      "R.PREM.EPIST.LATENT_COPY_MIX"
      "SRC.PREM.COPY_DEPENDENCE_TESTIMONY"
      "Positive Latent Common-Source Copying (0 < c < 1)"
      "Assigns strictly positive prior weight c to shared-source copying so asymptotic unanimity reverts to single-witness factor t / f."
      "epist.testimony_copy_rate=positive_latent_copy"
      true

  , mkReading
      "R.PREM.EPIST.COMMON_PRIOR_AGREEMENT"
      "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
      "Common Prior Forced Agreement (W_1 = 0)"
      "Assumes shared prior mu = nu and exact reports so common knowledge forces equal posteriors p = q."
      "epist.prior_gap=zero_aumann"
      true

  , mkReading
      "R.PREM.EPIST.WASSERSTEIN_PRIOR_GAP"
      "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
      "Heterogeneous Priors Bounded by Wasserstein-1"
      "Allows distinct priors mu != nu so persistent rational disagreement scales up to e_1 + W_1(mu_S, nu_S) + e_2."
      "epist.prior_gap=positive_wasserstein_bound"
      true

    /- Ontology, Modal Logic and Ground -/
  , mkReading
      "R.PREM.ONT.WELLFOUNDED_GROUND"
      "SRC.PREM.CONTINGENCY_GROUND"
      "Well-Founded Sustenance Terminating in Self-Existent Ground"
      "Enforces GroundingAdequacy and WellFounded sustains so every actual contingent traces to a necessary ungrounded root."
      "ont.grounding=wellfounded_self_existent"
      true

  , mkReading
      "R.PREM.ONT.BRUTE_OR_REGRESS"
      "SRC.PREM.CONTINGENCY_GROUND"
      "Brute Contingent Fact or Non-Terminating Regress"
      "Drops GroundingAdequacy or WellFounded sustains so contingent series require no necessary external ground."
      "ont.grounding=brute_or_infinite_regress"
      true

  , mkReading
      "R.PREM.ONT.CREATIVE_FREEDOM_L0"
      "SRC.PREM.MODAL_COLLAPSE_BARRIER"
      "Full Creative Freedom (L0)"
      "Requires an accessible empty creation alongside at least two distinct nonempty created populations."
      "ont.modal_level=L0_creative_freedom"
      true

  , mkReading
      "R.PREM.ONT.GLOBAL_COLLAPSE_L4"
      "SRC.PREM.MODAL_COLLAPSE_BARRIER"
      "Global Modal Collapse (L4)"
      "Every actual proposition holds necessarily across all accessible worlds (P subset box P), fixing creation uniquely."
      "ont.modal_level=L4_global_collapse"
      true

  , mkReading
      "R.PREM.ONT.NUMERICAL_CONTINUITY"
      "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
      "Strict Non-Branching Numerical Bearer Identity"
      "Requires a split-free, fusion-free PartialMatching so only the numerically identical victim receives redress."
      "ont.identity=numerical_partial_matching"
      true

  , mkReading
      "R.PREM.ONT.QUALITATIVE_REPLICA"
      "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
      "Qualitative Replica Sufficiency"
      "Treats a qualitatively matching successor or duplicate without numerical continuity as an adequate replacement."
      "ont.identity=qualitative_replica_only"
      true

    /- Hinge 1: Personal Fidelity vs Axiarchic Selection -/
  , mkReading
      "R.PREM.H1.PERSONAL_OWNER"
      "SRC.PREM.H1.SOURCE_OWNERSHIP"
      "Personal Ultimate Source Owns Pledge and Restores"
      "Attributes the pledging voice to the ultimate source (owner v = none) with cross-death ReturnPower discharging its covenant duty."
      "hinge1.actor_model=personal_source_owner"
      true

  , mkReading
      "R.PREM.H1.LOCAL_RESTORER"
      "SRC.PREM.H1.LOCAL_RESTORER_RIVAL"
      "Impersonal Selector Paired with Local Cross-Death Restorer"
      "Attributes the pledge and ReturnPower to a local creature (owner v = some c) under FairMenu axiarchic selection."
      "hinge1.actor_model=local_restorer_fair_menu"
      true

  , mkReading
      "R.PREM.H1.NO_RESTORER"
      "SRC.PREM.H1.IMPERSONAL_AXIARCHIC_SELECTOR"
      "Agentless Axiarchic Selection Without Any Restorer"
      "Sets canRestore = False for all voices so impersonal selection realizes recovery without personal performance or discharged pledge."
      "hinge1.actor_model=agentless_no_restorer"
      true

  , mkReading
      "R.PREM.H1.PROVENANCE_DISCRIMINATING"
      "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
      "Discriminating Provenance Calibration (falseAlarm < hit)"
      "Calibrates provenance traces with strictly lower false-alarm rate than hit rate so trace outcomes move sourceOdds."
      "hinge1.provenance_calibration=discriminating"
      true

  , mkReading
      "R.PREM.H1.PROVENANCE_NEUTRAL"
      "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
      "Uninformative Provenance Calibration (falseAlarm = hit)"
      "Equal hit and false-alarm rates give every tested provenance observation a neutral factor. Source odds then equal the record factor (recordFactor) times the coding odds. Only the coding odds remain when the record also has equal likelihood under both origins."
      "hinge1.provenance_calibration=neutral_uninformative"
      true

    /- Hinge 2: Evidential Horrors and Delayed Encounter -/
  , mkReading
      "R.PREM.H2.ADVERSE_RESOLVED_COST"
      "SRC.PREM.H2.RESOLVED_HISTORY_PENALTY"
      "Uncompensated Adverse Delay-and-Injury Cost"
      "Prices observed severe injury plus delay at G(3, true) < N(3, true), imposing a strict odds penalty even on resolved histories."
      "hinge2.record_factor=adverse_below_one"
      true

  , mkReading
      "R.PREM.H2.RESOLUTION_OFFSETS_COST"
      "SRC.PREM.H2.OBSERVED_RESOLUTION_GAIN"
      "Observed Resolution Step Ratio Offsets Prior Cost"
      "Conditioned on an observed resolution event with stepRatio(cost, resolved) >= N(cost) / G(cost), restoring joint ratio >= 1."
      "hinge2.resolution_update=offsetting_observed_gain"
      true

  , mkReading
      "R.PREM.H2.SENSITIVE_NOSEEUM"
      "SRC.PREM.H2.SIGHTING_MISS_BALANCE"
      "Discriminating Detection Forecast (underN < underG)"
      "Grants higher reason-detection sensitivity under G than N, making sightings favorable (sightingBF > 1) and misses costly (noseeumBF < 1)."
      "hinge2.detection_gap=positive_sensitive"
      true

  , mkReading
      "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS"
      "SRC.PREM.H2.SIGHTING_MISS_BALANCE"
      "Skeptical-Theist Neutral Miss (underG = underN)"
      "Equalizes detection sensitivity under G and N, neutralizing missed-reason cost (noseeumBF = 1) while forfeiting sighting value (sightingBF = 1)."
      "hinge2.detection_gap=zero_skeptical_neutral"
      true

  , mkReading
      "R.PREM.H2.COMPLETE_DELAY_WARRANT"
      "SRC.PREM.H2.DELAYED_ENCOUNTER_POLICY"
      "Complete Period-by-Period Warranted Delay Account"
      "Supplies an independently warranted ground for every deprived slot in [0, reviewAt) prior to first joyful encounter."
      "hinge2.delay_account=complete_warranted"
      true

    /- Hinge 3: Creator Self-Revelation vs Commissioned Agent -/
  , mkReading
      "R.PREM.H3.NEUTRAL_BITS"
      "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
      "Equal Specification Lengths (creatorBits = agentBits)"
      "Sets zero complexity-bit bias between self-revelation and commissioned agency so evidence ratios decide alone."
      "hinge3.complexity_prior=neutral_equal_bits"
      true

  , mkReading
      "R.PREM.H3.INCARNATION_PENALTY_BITS"
      "SRC.PREM.H3.SIGNED_COMPLEXITY_PENALTY"
      "Conservative Steelman Incarnation Bit Penalty (extraBits > 0)"
      "Let d be the creator code length minus the agent code length and B the product of the cosmology, vindication and prerogative factors. A positive d favors the agent in the coding prior. The creator leads exactly when B > 2^d, the hypotheses tie at B = 2^d, and the agent leads exactly when B < 2^d."
      "hinge3.complexity_prior=incarnation_bit_penalty"
      true

  , mkReading
      "R.PREM.H3.CREATOR_SHORTER_BITS"
      "SRC.PREM.SIGNED_CODE_NEUTRALITY"
      "Shorter Relational Self-Revelation Specification (creatorBits < agentBits)"
      "Assigns lower description length to self-revelation when commissioned-agent readings require auxiliary clauses to fit prerogative texts."
      "hinge3.complexity_prior=creator_shorter_bits"
      true

  , mkReading
      "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
      "SRC.PREM.H3.INCARNATION_PREROGATIVE_BF"
      "Combined evidence clears the creator's coding penalty"
      "Let B be the product of the cosmology, vindication and prerogative factors and d the creator code length minus the agent code length. The creator leads exactly when B > 2^d. The hypotheses tie at B = 2^d and the agent leads when B < 2^d. With equal cosmology and vindication forecasts, B equals the prerogative factor."
      "hinge3.prerogative_verdict=clears_threshold"
      true

  , mkReading
      "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"
      "SRC.PREM.H3.COMMISSIONED_AGENT_RIVAL"
      "The commissioned agent leads below the combined evidence threshold"
      "Let B be the product of the cosmology, vindication and prerogative factors and d the creator code length minus the agent code length. The commissioned agent leads exactly when B < 2^d. At B = 2^d the hypotheses tie, and above that threshold the creator leads."
      "hinge3.prerogative_verdict=agent_retains_lead"
      true

    /- Hinge 4: Free Refusal vs Restorative Grace -/
  , mkReading
      "R.PREM.H4.VOLUNTARY_ONLY"
      "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
      "Voluntary-Only Assessed Seal Policy"
      "Enforces HonorsOnlyVoluntarySeals so cessation occurs iff a creature executes an uncoerced, competent, irreversibility-informed seal."
      "hinge4.seal_policy=voluntary_assessed_only"
      true

  , mkReading
      "R.PREM.H4.UNRESTRICTED_SEAL"
      "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
      "Unrestricted Transition-Law Seal Without Voluntariness Assessment"
      "Uses SharedCore without HonorsOnlyVoluntarySeals, allowing coerced or uninformed seals to terminate a life."
      "hinge4.seal_policy=unrestricted_core_only"
      true

  , mkReading
      "R.PREM.H4.UNIFORM_CAP"
      "SRC.PREM.H4.FINITE_RESISTANCE_CAP"
      "Uniform Sub-Unit Stay-Chance Cap (stayChance <= c < 1)"
      "Bounds the probability of staying unsettled below c < 1 at every occasion, driving P(Unsettled) to 0 and yielding almost-sure settlement."
      "hinge4.resistance_dynamics=uniform_stay_cap"
      true

  , mkReading
      "R.PREM.H4.HARDENING"
      "SRC.PREM.H4.HARDENING_CLOSES_ASSENT"
      "Cumulative Character Hardening Closing Future Assent"
      "Applies HardensAfter(limit + 1) so repeated clear-light declines close future assent without any formal seal."
      "hinge4.resistance_dynamics=cumulative_hardening"
      true

  , mkReading
      "R.PREM.H4.OSCILLATION"
      "SRC.PREM.H4.UNBOUNDED_OSCILLATION_OPEN"
      "Uncapped Endless Deliberation and Alternating Refusal"
      "Allows stayChance = 1 or alternating decline/deliberate trajectories so neither universal reconciliation nor cessation holds."
      "hinge4.resistance_dynamics=unbounded_oscillation"
      true

  , mkReading
      "R.PREM.H4.CONDITIONAL_SEAL"
      "SRC.PREM.H4.VOLUNTARY_SEAL_POLICY"
      "Voluntary Conditional Cessation Seal Permitted"
      "Permits voluntary assessed cessation seals under clear light and competence without requiring unending conscious torment."
      "hinge4.conditional_seal=permitted_voluntary"
      true

    /- Hinge 5: Pre-Human Animal Pain and Full Mortal Hiddenness -/
  , mkReading
      "R.PREM.H5.POSITIVE_RESERVE"
      "SRC.PREM.H5.NONSELECTIVE_RESERVE_WEIGHT"
      "Positive Non-Selective Reserve Weight (w > 0)"
      "Allocates positive prior mass w > 0 to a non-selective policy matching rival incidence, flooring likelihood ratios at w and blocking collapse."
      "hinge5.reserve_weight=positive_floor_w"
      true

  , mkReading
      "R.PREM.H5.ZERO_RESERVE"
      "SRC.PREM.H5.SELECTIVE_PREVENTION_CAP"
      "Zero Non-Selective Reserve Weight (w = 0, Uniform Cap c < 1)"
      "Commits wholly to selective prevention under uniform cap c < 1, driving joint PainPanel likelihood ratios to 0."
      "hinge5.reserve_weight=zero_asymptotic_collapse"
      true

  , mkReading
      "R.PREM.H5.POSTMORTEM_UNOBSERVED"
      "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"
      "Unobserved Postmortem Extension Preserves Mortal Ratio"
      "Marginalizes any postmortem Markov kernel over unobserved coordinates, keeping archived mortal likelihood ratios invariant."
      "hinge5.postmortem_observation=unobserved_invariant"
      false

  , mkReading
      "R.PREM.H5.POSTMORTEM_OBSERVED"
      "SRC.PREM.H5.POSTMORTEM_RATIO_INVARIANCE"
      "Observed Postmortem Encounter Multiplies Joint Mass by q"
      "Conditions on an explicitly observed postmortem coordinate with conditional chance q, updating joint mass by factor q."
      "hinge5.postmortem_observation=observed_factor_q"
      true

    /- Moral Allocation, Safeguarding and AI -/
  , mkReading
      "R.PREM.ALLOC.BEARER_FLOOR"
      "SRC.PREM.BEARER_NONFUNGIBLE_FLOOR"
      "Non-Fungible Per-Bearer Floor and Victim-Directed Redress"
      "Enforces FloorOn for every individual bearer and requires actual receipt by the injured victim for redress."
      "ethics.allocation_rule=bearer_nonfungible_floor"
      true

  , mkReading
      "R.PREM.ALLOC.AGGREGATE_SUM"
      "SRC.PREM.AGGREGATE_UTILITARIAN_SUM"
      "Unrestricted Cardinal Total-Welfare Maximization"
      "Maximizes aggregate cardinal welfare sum_i u_i without per-bearer floors or recipient-indexed redress routing."
      "ethics.allocation_rule=aggregate_utilitarian_sum"
      true

  , mkReading
      "R.PREM.SAFE.STRENGTHENED"
      "SRC.PREM.STRENGTHENED_SAFEGUARDING"
      "Strengthened Safeguarding Suite with Bounded Review"
      "Requires AllTwelve plus NonIgnoringParticipation, NonWithholdingRestoration, and BoundedReview deadline release."
      "safeguarding.contract_tier=strengthened_suite"
      true

  , mkReading
      "R.PREM.SAFE.STATIC_TWELVE"
      "SRC.PREM.STRENGTHENED_SAFEGUARDING"
      "Static Baseline Twelve Contracts Only"
      "Checks only AllTwelve without non-ignoring participation, non-withholding restoration, or bounded provisional-hold expiration."
      "safeguarding.contract_tier=static_twelve_only"
      true

  , mkReading
      "R.PREM.SAFE.COALITION_ESCROW"
      "SRC.PREM.COALITION_WHISTLEBLOWING"
      "Coalition-Proof Whistleblowing Escrow Frontier"
      "Requires verification accuracy q and penalty F above the coalition-adjusted threshold F > (1 - q) * R / q^2 + (D / k) / q."
      "safeguarding.whistleblowing=coalition_resistant_escrow"
      true

  , mkReading
      "R.PREM.SAFE.FORGIVING_DP_AUDIT"
      "SRC.PREM.FORGIVING_DP_DETERRENCE"
      "Differentially Private One-Period Forgiving Audit"
      "Operates at capped response rate r = min(a, 1 / (s + 1)) with privacy ratio s > 1 and positive false-alarm budget a > 0."
      "safeguarding.audit_regime=forgiving_pure_dp"
      true

  , mkReading
      "R.PREM.AI.OPEN_STANDING"
      "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
      "Behavioral Underdetermination Leaving AI Standing Open"
      "Treats public technical performance as insufficient to settle experience, pain, moral standing, personhood, or culpability."
      "ai.standing_criterion=open_underdetermined"
      true

  , mkReading
      "R.PREM.AI.BEHAVIORAL_SUFFICIENCY"
      "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
      "Functional-Behavioral Sufficiency for Status Classification"
      "Assumes complete public performance or functional profile uniquely fixes experiential and moral standing."
      "ai.standing_criterion=behavioral_sufficiency"
      true

    /- Rival Worldview Primary Parameter Anchors -/
  , mkReading
      "R.PREM.RIVAL.PHYSICALIST_CLOSURE"
      "SRC.PREM.RIVAL.REDUCTIVE_PHYSICALISM"
      "Single Physical Substance and Causal Closure"
      "Fixes ontology to one physical kind, accepting brute foundations or regress and functional realization."
      "rival.reductive_physicalism=single_physical_substance"
      true

  , mkReading
      "R.PREM.RIVAL.SECULAR_MORAL_FLOOR"
      "SRC.PREM.RIVAL.NATURALISTIC_MORAL_REALISM"
      "Autonomous Non-Theistic Moral Realism with Dignity Floor"
      "Affirms objective dignity floors independent of divine existence while treating victim redress as delivery-contingent."
      "rival.naturalistic_moral_realism=autonomous_dignity_floor"
      true

  , mkReading
      "R.PREM.RIVAL.KANTIAN_HIGHEST_GOOD"
      "SRC.PREM.RIVAL.KANTIAN_POSTULATES"
      "Kantian Non-Instrumentalization and Practical Postulates"
      "Prohibits sacrificing bearers for aggregate gain and links Highest Good proportionality to practical postulates."
      "rival.kantian=kingdom_of_ends_postulates"
      true

  , mkReading
      "R.PREM.RIVAL.RAWLSIAN_LEXIMIN"
      "SRC.PREM.RIVAL.RAWLSIAN_CONTRACTUALISM"
      "Rawlsian Leximin Primary Goods and Bilateral Justification"
      "Secures the worst-off social position behind the veil of ignorance while separating institutional fairness from individual redress delivery."
      "rival.rawlsian=leximin_bilateral_justification"
      true

  , mkReading
      "R.PREM.RIVAL.KALAM_FREE_TAWHID"
      "SRC.PREM.RIVAL.ISLAMIC_TAWHID_KALAM"
      "Classical Kalam Free Creation and Strict Tawhid"
      "Affirms timeless free origination, prophetic vindication without incarnation, and unique scalar final settlement."
      "rival.islamic_kalam=free_tawhid_commissioned"
      true

  , mkReading
      "R.PREM.RIVAL.NONDUAL_ONE_AWARENESS"
      "SRC.PREM.RIVAL.NONDUALISM_ANATTA"
      "Unified Non-Dual Awareness or Conditioned Process Non-Self"
      "Dissolves ego-clinging into unified awareness or conditioned aggregates while confronting non-fungible victim identity."
      "rival.nondualism_anatta=non_egoic_unity_or_process"
      true

  , mkReading
      "R.PREM.RIVAL.KARMA_EXACT_RIPENING"
      "SRC.PREM.RIVAL.THERAVADA_KARMA"
      "Intentional Karmic Seed Ripening Across Rebirth Streams"
      "Orders moral consequences by volitional quality across causal streams without inferring past fault from present injury."
      "rival.theravada=intentional_karmic_stream"
      true

  , mkReading
      "R.PREM.RIVAL.OPEN_FUTURE_PERSUASION"
      "SRC.PREM.RIVAL.OPEN_PROCESS_THEISM"
      "Open Branching Future with Purely Persuasive Appeals"
      "Preserves open creaturely continuations at every date while conditioning guaranteed triumph on non-perpetual refusal."
      "rival.open_process=open_persuasive_future"
      true

  , mkReading
      "R.PREM.RIVAL.SIMULATION_CONTINGENT_HOST"
      "SRC.PREM.RIVAL.SIMULATIONISM"
      "Programmable Host Simulation with Contingent Substrate"
      "Treats physical dynamics as computation on a possibly contingent host while leaving phenomenal valence underdetermined."
      "rival.simulationism=contingent_computational_host"
      true

  , mkReading
      "R.PREM.RIVAL.DEBUNKING_ORIGIN_UNDERCUT"
      "SRC.PREM.RIVAL.COGNITIVE_DEBUNKING"
      "Truth-Insensitive Causal Origin Undercutting Witness"
      "Models belief endorsement driven by non-truth-tracking incentives so origin discovery lowers posterior odds."
      "rival.cognitive_debunking=origin_undercuts_witness"
      true
  ]

theorem premiseSources_valid : sourceIdsValid premiseSources = true := by
  decide

theorem premiseReadings_valid : readingsValid premiseSources premiseReadings = true := by
  decide

theorem premiseSources_nonempty : 38 ≤ premiseSources.length := by
  decide

end DDF.Sources
