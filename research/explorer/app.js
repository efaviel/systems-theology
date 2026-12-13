// Divine Design Framework: Formal Kernel Explorer (Standalone Vanilla ES Module)
// Zero external runtime dependencies; exact BigInt rational logic matching DDF.Kernel.LogicEngine.

const REPO_GITHUB_BLOB = "https://github.com/efaviel/systems-theology/blob/main/research/";

const AXES_8 = [
  { key: "grounding", short: "Gnd", label: "Grounding" },
  { key: "contingency", short: "Ctg", label: "Contingency" },
  { key: "consciousness", short: "Con", label: "Consciousness" },
  { key: "sinPrivation", short: "Sin", label: "Sin / Privation" },
  { key: "nonFungibleFloor", short: "Flr", label: "Non-Fungible Floor" },
  { key: "victimRedress", short: "Red", label: "Victim Redress" },
  { key: "historicalFit", short: "His", label: "Historical Fit" },
  { key: "finality", short: "Fin", label: "Finality" }
];

// ============================================================================
// 1. EXACT BIGINT RATIONAL ARITHMETIC (matches Lean 4 Rat and formatRat)
// ============================================================================

function bigAbs(n) {
  return n < 0n ? -n : n;
}

function bigGcd(a, b) {
  let x = bigAbs(a);
  let y = bigAbs(b);
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x === 0n ? 1n : x;
}

function parseNonNegBigInt(raw) {
  if (typeof raw === "bigint") return raw < 0n ? 0n : raw;
  if (typeof raw === "number") {
    if (!Number.isFinite(raw) || raw <= 0) return 0n;
    return BigInt(Math.trunc(raw));
  }
  const s = String(raw ?? "").trim();
  if (/^\+?\d+$/.test(s)) return BigInt(s);
  return 0n;
}

export class Rat {
  constructor(num, den = 1n) {
    if (den === 0n) throw new Error("Division by zero in Rat");
    let n = BigInt(num);
    let d = BigInt(den);
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    if (n === 0n) {
      this.num = 0n;
      this.den = 1n;
    } else {
      const g = bigGcd(n, d);
      this.num = n / g;
      this.den = d / g;
    }
  }

  static of(n, d = 1n) {
    return new Rat(n, d);
  }

  static tryParse(raw) {
    if (raw instanceof Rat) return raw;
    if (typeof raw === "number") {
      if (!Number.isFinite(raw)) return null;
      return Rat.tryParse(String(raw));
    }
    const s = String(raw ?? "").trim();
    if (!s) return null;
    if (s.includes("/")) {
      const parts = s.split("/");
      if (parts.length !== 2) return null;
      const a = parts[0].trim();
      const b = parts[1].trim();
      if (!/^[+-]?\d+$/.test(a) || !/^[+-]?\d+$/.test(b)) return null;
      const d = BigInt(b);
      if (d === 0n) return null;
      return new Rat(BigInt(a), d);
    }
    if (/^[+-]?\d+$/.test(s)) {
      return new Rat(BigInt(s), 1n);
    }
    if (/^[+-]?\d*\.\d+$/.test(s) || /^[+-]?\d+\.\d*$/.test(s)) {
      const neg = s.startsWith("-");
      const clean = s.replace(/^[+-]/, "");
      const [intPart, fracPart] = clean.split(".");
      const frac = fracPart || "";
      const digits = (intPart || "0") + frac;
      const den = 10n ** BigInt(frac.length);
      const num = BigInt(digits) * (neg ? -1n : 1n);
      return new Rat(num, den);
    }
    return null;
  }

  add(o) {
    return new Rat(this.num * o.den + o.num * this.den, this.den * o.den);
  }

  sub(o) {
    return new Rat(this.num * o.den - o.num * this.den, this.den * o.den);
  }

  mul(o) {
    return new Rat(this.num * o.num, this.den * o.den);
  }

  div(o) {
    if (o.num === 0n) throw new Error("Rat division by zero");
    return new Rat(this.num * o.den, this.den * o.num);
  }

  pow(exp) {
    let e;
    if (typeof exp === "bigint") {
      if (exp < 0n) throw new Error("Rat.pow expects nonnegative int");
      e = exp;
    } else {
      const n = Number(exp);
      if (!Number.isInteger(n) || n < 0) throw new Error("Rat.pow expects nonnegative int");
      e = BigInt(n);
    }
    return new Rat(this.num ** e, this.den ** e);
  }

  static twoPow(k) {
    const ki = Number(k);
    if (ki >= 0) return new Rat(1n << BigInt(ki), 1n);
    return new Rat(1n, 1n << BigInt(-ki));
  }

  cmp(o) {
    const lhs = this.num * o.den;
    const rhs = o.num * this.den;
    return lhs < rhs ? -1 : lhs > rhs ? 1 : 0;
  }

  eq(o) { return this.cmp(o) === 0; }
  lt(o) { return this.cmp(o) < 0; }
  le(o) { return this.cmp(o) <= 0; }
  gt(o) { return this.cmp(o) > 0; }
  ge(o) { return this.cmp(o) >= 0; }

  format() {
    return this.den === 1n ? this.num.toString() : `${this.num}/${this.den}`;
  }

  toApprox(decimals = 4) {
    const neg = this.num < 0n;
    const scale = 10n ** BigInt(decimals);
    const absN = bigAbs(this.num);
    const scaled = (absN * scale * 2n + this.den) / (2n * this.den);
    const intPart = scaled / scale;
    const fracPart = (scaled % scale).toString().padStart(decimals, "0").replace(/0+$/, "");
    const sign = neg && (intPart !== 0n || fracPart !== "") ? "-" : "";
    return fracPart ? `${sign}${intPart}.${fracPart}` : `${sign}${intPart}`;
  }
}

const RAT_ZERO = Rat.of(0n);
const RAT_ONE = Rat.of(1n);

// ============================================================================
// 2. THE 6 IRREDUCIBLE SUPER-ENGINES CATALOG (K.SUF.018 / K.ONT.038)
// ============================================================================

const SIX_SUPER_ENGINES = [
  {
    id: "SE1",
    number: 1,
    leanCtor: "SuperEngine.fiberGaloisBlindness",
    cluster: "epistemic_modal",
    clusterLabel: "Epistemic, Variational & Modal",
    name: "Fiber-Galois Blindness",
    subtitle: "Quotients, Deflationary Interiors & Coalition Quorums",
    bridgeIds: ["E1", "E8"],
    bridgeSummary: "Powers the Fiber-Quotient (E1) and Bounded-Order Contract / Quorum (E8) Scripture <-> Reality bridges.",
    lineage: "Quotient Maps / Fibers, Birkhoff-Ore Galois Connections, Pawlak Rough-Set Interiors, Le Cam / Blackwell Bayes Risk, Hypergraph Hitting Sets, BFT Quorums (3f < n)",
    irreduciblePrimitive: "Pure set-theoretic and order-theoretic observational indistinguishability (obs x = obs y) and deflationary interior operators; requires zero linearity, iteration, convexity, or sigma-additive measure.",
    coreFormula: "(exists D, forall s, D(obs(s)) = P(s)) <-> (obs(s1) = obs(s2) -> P(s1) = P(s2));   op(x) <= x, op(op(x)) = op(x)",
    extraFormulas: [
      "Le Cam stochastic floor: R*(W) >= min(pi * L_FN, (1 - pi) * L_FP) * (1 - TV(W(s1), W(s2))).",
      "Two-sided contract completeness forces a bounded order interval [L, U]; pairwise-overlapping BFT quorums require 3f < n."
    ],
    plainIdea: "No downstream cleverness can recover a distinction the observation channel erased, and one-sided checklists pass vacuously by silence or freeze unless paired with bounded liveness and orthogonal upstream probes.",
    cure: "Add an upstream orthogonal channel or active intervention, pair non-derogable safety floors with bounded liveness deadlines ([L, U]), enforce deflationary philology interiors, and require intersecting BFT quorums (3f < n).",
    flagshipConclusions: ["K.ONT.033", "K.ONT.041", "K.SUF.018", "K.HIS.044", "K.INS.068"],
    domains: [
      { domain: "L0..L3 vs. L4 Bisimulation Curtain & Noisy-Sensor Forcing", summary: "Outward behavior underdetermines interior fidelity; carrier-parametric 12-draw noisy sensors beat every blind policy (3/4 vs 1/3).", module: "DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions" },
      { domain: "Safeguarding Anti-Bypassing & Paper-Compliance Vacuums", summary: "Static checklists are trivially passed by silent refusal; 6-signal and twin-incident anti-bypassing require active two-sided [L, U] contracts.", module: "DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing" },
      { domain: "Stage-1 Philology Deflationary Interiors", summary: "Original-language restriction operators satisfy op(x) <= x and idempotence, preventing downstream theology from smuggling readings.", module: "DDF.Kernel.PhilologyLattice" },
      { domain: "Historical Custody Galois Connections & 9/140 Repair Floor", summary: "Fiber-Galois retractions, decisive hitting-set readouts, and label-fault quorum survival govern testimony custody.", module: "DDF.UnifiedReality.HingesAndCalibration.HistoricalCustodyGaloisAndMDL" },
      { domain: "Consciousness, Covert Awareness & AI Transcript Blindness", summary: "Bedside motor tests leave a strictly positive CMD floor while fluent text transcripts cap AI consciousness posteriors.", module: "DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds" },
      { domain: "Arrow Ultrafilters, Discursive Dilemma & BFT Quorums", summary: "Complement-deciding filters collapse to a dictator whereas intersecting quorums certify safety at 3f < n.", module: "DDF.FrontierDiscovery.SocialChoiceArrowUltrafilterTheorem" }
    ],
    matchModules: [
      "ModalAndOntology", "OrderAndLattices", "CoalitionRigidity", "ResponsePlansAndClockFamilies",
      "BinaryChannelAndBayesDecision", "ConsciousnessQualiaAndIntentionality", "BodienCovertConsciousnessDiagnosticBounds",
      "SleeperTriggerHardeningAndLatentRoleFactorization", "MultiContextFormationAndOODGeneralization",
      "EndogenousChoiceMirageAndInterventionDissociation", "TwoChannelPredictionErrorAndMeaningGap",
      "UpstreamSemanticBindingAndVerifierBlindness", "InteriorBosonicEPNIAndDirichletToNeumannInversion",
      "EzekielCausalOrderAndWholeLifeNonRecency", "MindModelAndArtificialAgency",
      "InformationEscalationLadderSeparation", "FiniteVocabularyCompressionAndFramingReversal",
      "ZeroKnowledgeAndInteractiveProofs", "DifferentialPrivacyAndConfidentDisclosure",
      "UniversalDiagonalCantorTarskiRiceGodel", "AlgorithmicInformationKolmogorovIncompressibility",
      "MathlibKLDataProcessing", "FanoAndChannelCapacity", "ShannonSourceChannelSeparation",
      "PersonalFidelityVsAxiarchicSelectorHinge", "CovenantalRivalAndArchiveSelectionBounds",
      "PaperComplianceVacuumAndBellmanDisclosure", "RetrainingContaminationCapabilityLatticeAndPermanentAccusation",
      "PhilologyLattice", "EpistemicAntiPromotionAndJurisdictionBarriers",
      "MosaicHomomorphismAndFiduciaryDelegationBoundaries", "SocialChoiceArrowUltrafilterTheorem",
      "NormalizationOfDevianceAndDiscursiveDilemma", "ByzantineFaultToleranceAndWitnessQuorum",
      "SafeguardingFormalVerificationSuite", "DueProcessFairHearingAndRecusal",
      "ContractConsentCoercionAndDuress", "CommonsGovernanceAndPolycentricRules",
      "AlgorithmicRecourseAndDueProcess", "MechanismDesignAndIncentiveCompatibility",
      "SubgamePerfectInstitutionGames", "InstitutionsPowerAndAccountability",
      "HistoricalCustodyGaloisAndMDL", "FlourishingSabbathHealingAndAntiBypassing",
      "FourPillarsAndSharedBudgetCoupling", "ExecutionBridgeTraditionQuotientAndRestrictedJustice",
      "SingleCarrierAttributeLadderAndHingeExtensions", "TheodicyArenaAndSixEngineIndependence",
      "RootedDecisionAndIntrinsicGain", "AIMoralStandingAndNonDelegableStewardship",
      "GaussianDPTradeoffAndOversightWalls"
    ],
    matchKeywords: ["fiber", "galois", "quotient", "bisimulation", "underdetermin", "data processing", "le cam", "paper-compliance", "vacuum", "ultrafilter", "byzantine", "quorum", "deflationary", "interior operator", "anti-bypassing", "sleeper", "covert consciousness", "verifier blindness"]
  },
  {
    id: "SE2",
    number: 2,
    leanCtor: "SuperEngine.switchedAffineViability",
    cluster: "dynamical_structural",
    clusterLabel: "Dynamical, Conservation & Spectral",
    name: "Switched Affine Dynamics & Viability",
    subtitle: "Contractions, Two-Cycles & Exogenous Trap-Basin Rescue",
    bridgeIds: ["E3", "E4"],
    bridgeSummary: "Powers the Affine Duhamel Contraction (E3) and Absorbing Trap-Basin Rescue (E4) Scripture <-> Reality bridges.",
    lineage: "Banach Contractions, Discrete Duhamel Recurrences, Switched Affine Semigroups, Periodic Two-Cycles, Aubin Viability Kernels",
    irreduciblePrimitive: "Non-commutative sequential state updates (T_1 o T_2 != T_2 o T_1) and positively invariant trapping basins (Lost s /\\ ~Rescue -> Lost (step s)).",
    coreFormula: "x_(t+1) = a_t * x_t + b_t;   forall s in B, forall u in U_int, step(u, s) in B",
    extraFormulas: [
      "Discrete Duhamel contraction: |a| < 1 yields x_t -> b / (1 - a); a > 1 diverges past every finite bound.",
      "Positive basin invariance: once trapped in B, ordinary internal effort cannot escape; restoration requires orthogonal exogenous rescue."
    ],
    plainIdea: "Open, externally anchored feedback loops contract geometrically into stable life rhythms (such as Sabbath two-cycles), whereas closed self-amplifying loops blow up and supercritical shocks lock systems into self-sealing basins that require outside rescue.",
    cure: "Anchor contraction to external truth (|a| < 1), use hysteresis gating to remove compulsive forcing (b = 0), preserve Sabbath/respite alternating rhythms, and supply exogenous barrier-crossing rescue when viability is breached.",
    flagshipConclusions: ["K.ONT.038", "K.ONT.041", "K.PER.048", "K.SUF.018"],
    domains: [
      { domain: "Sabbath 6+1 & Spirit Indwelling Two-Cycles", summary: "Alternating work/rest and non-coercive indwelling form stable periodic attractors shattered by unilateral betrayal resets.", module: "DDF.UnifiedReality.MindBioAndFormation.WholeHumanHouseholdAndChurchLifecycle" },
      { domain: "Parametric Lifecycle & Covenant Equilibrium", summary: "Data-only ParametricLifecycleEngine proves lifecycle equilibrium laws across distinct carrier parameters.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions" },
      { domain: "10-Stage Broken Formation & Somatic Lock-In", summary: "Supercritical shocks close the openness gate into a self-sealing basin requiring somatic or exogenous intervention.", module: "DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor" },
      { domain: "Predatory Millstone Debt vs. Jubilee Reset", summary: "Seizing livelihood tools traps debtors in permanent insolvency; scheduled Jubilee resets restore contraction.", module: "DDF.Economics.DebtUsuryAndJubileeResetDynamics" },
      { domain: "Scrupulosity Spirals & Trauma Respite Corridors", summary: "Greedy reassurance adds positive forcing b > 0 trapping compulsion, while hysteresis gating and respite corridors restore stability.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor" }
    ],
    matchModules: [
      "DiscreteAffineDynamics", "ViabilityKernel", "DynamicalSystemsAndControl",
      "IsolationOverfittingAndOpenSystemReception", "ScrupulosityReassuranceSpiralAndMultiscaleAging",
      "TopologicalSegregationAndIteratedLearningBottleneck", "EmbodiedHabitAndWillFormation",
      "GeneRegulatoryNetworksAndHomeostasis", "DebtUsuryAndJubileeResetDynamics",
      "CurriculumOrderingAndPrematureAutonomy", "GenerationalTraumaAndTransmission",
      "AttachmentAndTraumaDynamics", "StochasticProcessesMarkovErgodicity",
      "MonetaryStabilityInflationAndCantillonEffects", "StochasticMartingaleEpistemics",
      "BrokenFormationPipelineAndSelfSealingAttractor", "MindAttributionCrueltyFluidCompensationAndSomaticBasin",
      "EndogenousCapacityMillstoneDebtAndHousingTransition", "EcosystemTrophicNetworksAndResilience",
      "AddictionCompulsionAndAgencyErosion", "SafeJustCorridorRobustRepairAndSabbathConservation",
      "EpistemicLockInAndPolarizationPhaseTransition", "DevelopmentalMorphogenesisAndCanalization",
      "PlanetaryBoundariesAndSustainability", "EpistemicEchoChambersAndPropaganda",
      "FreeRefusalVsRestorativeGraceHinge", "PrivationAndCorruptionMechanics",
      "WholeHumanHouseholdAndChurchLifecycle", "NonCoerciveSpiritIndwellingAndSanctification",
      "PositiveFlourishingCovenantJoyAndSabbath", "RespiteLamentAndHorrorCorridor",
      "CulpabilityTraumaAddictionGrace", "CompleteAttributeLadderAndSixEngineUnification"
    ],
    matchKeywords: ["duhamel", "switched affine", "viability", "contraction", "two-cycle", "trap basin", "self-sealing", "absorbing", "barrier", "somatic", "millstone", "jubilee", "reassurance spiral", "sabbath", "respite", "addiction", "hardening"]
  },
  {
    id: "SE3",
    number: 3,
    leanCtor: "SuperEngine.networkHodgeConservation",
    cluster: "dynamical_structural",
    clusterLabel: "Dynamical, Conservation & Spectral",
    name: "Network Conservation & Discrete Exterior Calculus",
    subtitle: "Hodge Decomposition, Hall Bearer Floors & Two-Clock Continuity",
    bridgeIds: ["E7", "E10"],
    bridgeSummary: "Powers the Non-Fungible Bearer / Hall Conservation (E7) and Graph Laplacian / Two-Clock Continuity (E10) Scripture <-> Reality bridges.",
    lineage: "Kirchhoff / Eckmann Hodge Decomposition, Discrete Exterior Calculus & Cellular Sheaves, Schur-Complement DtN Maps, Hall's Marriage Theorem, Girard Linear Logic, Four-Gamete Crossing Core",
    irreduciblePrimitive: "Linear cochain orthogonality (im d (+) ker d*), homological cycle obstruction (H^1), and bearer-indexed substructural conservation over Q and Z.",
    coreFormula: "C^1 = im(d) (+) ker(d*);   Hall Feasibility <-> Linear-Logic Phase Conservation <-> Bearer-Preserving OT",
    extraFormulas: [
      "Dirichlet energy & DtN Schur complement: x^T L x = (1/2) sum W_ij (x_i - x_j)^2 >= 0;  Lambda = L_BB - L_BI * L_II^(-1) * L_IB.",
      "Two-Clock Continuity: separating histDAG from sustainingDAG excises ongoing harm without erasing historical truth."
    ],
    plainIdea: "Persons are never fungible scalars in an aggregate sum, network cycles control whether mutual credit can clear (H^1 = 0 forbids circulation), boundary switches flip interior fates, and genuine healing severs sustaining harm while preserving named bearers and history.",
    cure: "Enforce named bearer-indexed floors and victim-authorized redress, audit H^1 cycle cohomology and DtN boundary conditions, and sever corrupted sustaining causes on a two-clock DAG without erasing historical truth.",
    flagshipConclusions: ["K.ONT.035", "K.ONT.038", "K.SUF.018", "K.PER.048", "K.MAT.103"],
    domains: [
      { domain: "Hodge Clearing Wall, Sardex 769/1000 & Cantillon Traps", summary: "Acyclic sheaf cohomology (H^1 = 0) forces zero clearing while calibrated Sardex cycles bound net imbalance at 769/1000.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.GLAseityAutopoiesisHodgeCantillon" },
      { domain: "8-Account Theodicy Arena & Pre-Human Animal Companion", summary: "Named human and pre-human animal bearers resist anonymous aggregate offsetting; no-payment companion proves named redress necessity.", module: "DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence" },
      { domain: "Hall Marriage, Linear Logic & Typed Moral Repair", summary: "Anonymous welfare maximization leaves injured victims unrepaired; victim-authorized linear-logic debt release blocks third-party coercion.", module: "DDF.FrontierDiscovery.TypedMoralRepairHallBoundary" },
      { domain: "Electrical DtN = Jubilee Potential & Mechanotransduction", summary: "Identical interior force-balance equations yield opposite tissue or credit fates purely from a Schur-complement boundary switch.", module: "DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction" },
      { domain: "Causal-Set Decks (N_4 = 10, k <= 9) & Graph Homology", summary: "Exact five-invariant causal-set deck separation, middle Betti homology, and manuscript Four-Gamete stemma crossings (det = -2).", module: "DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks" },
      { domain: "Two-Clock Restoration & Partial-Order Non-Valorization", summary: "Partial orders reconcile redeemed maximality with never calling evil good; two-clock restoration keeps history intact.", module: "DDF.FrontierDiscovery.PartialOrderNonValorizationAndConsummatedAuthorship" }
    ],
    matchModules: [
      "FiniteIncidenceComplex", "WeightedGraphLaplaciansAndFlows", "NonFungibleMatchingAndPhase",
      "SubstructuralDeonticLinearLogicOfMoralDebt", "StemmaObstructionHittingSetAndModalDepthLimit",
      "PersonalFidelityVsImpersonalAggregation", "HallMarriageNonFungibleAllocationBoundary",
      "TypedMoralRepairHallBoundary", "BearerPreservingOptimalTransportRedress",
      "RecycledMatterHallObstructionAndGapTrilemma", "PartialOrderNonValorizationAndConsummatedAuthorship",
      "NonOffsettingTrialArchitectureAndMeasurementInvariance", "MultiObjectiveParetoAndLexicographicEthics",
      "SufferingWoundAndNonFungibleRedress", "HumanDignityRightsAndNonDerogableFloors",
      "JusticeRedressAndFinality", "WorldviewParetoFrontier", "CrossLayerConstraintDiscovery",
      "PhysicsToTheologyConstraints", "InequalityGiniAtkinsonAndPovertyFloors",
      "NewCreationResurrectionAndContinuity", "GridPhaseSynchronizationAndFaultCurrent",
      "ThreeWayBiologicalRepairAndBoundaryMechanotransduction", "GraphLaplaciansAndTrustNetworks",
      "NoetherSymmetryAndConservation", "ConstitutiveBearerTwoClockRestorationAndStagePrivation",
      "LyapunovDynamics", "TimeCausationAndPersistence", "RedemptionHealingAndConsummation",
      "SpacetimeCausalityAndRelativity", "GeneralRelativityCausalStructure",
      "GLAseityAutopoiesisHodgeCantillon", "TheodicyArenaAndSixEngineIndependence",
      "ConnectedFiveInvariantCausalDecks", "CausalSetUniversalHigherDeck",
      "CausalDimensionHomologyAndGroundingGL", "OpenCombinatoricsCausalDecksAndKemeny",
      "MoralPerfectionNonCoerciveLoveAndTheodicy"
    ],
    matchKeywords: ["hodge", "exterior calculus", "sheaf", "cohomology", "sardex", "cantillon", "non-fungible", "hall marriage", "bearer", "linear logic", "optimal transport", "partial order", "pareto", "non-valorization", "laplacian", "schur complement", "dirichlet-to-neumann", "two-clock", "histdag", "causal-set", "deck", "betti"]
  },
  {
    id: "SE4",
    number: 4,
    leanCtor: "SuperEngine.variationalFreeEnergyMDL",
    cluster: "epistemic_modal",
    clusterLabel: "Epistemic, Variational & Modal",
    name: "Variational Selection, Free-Energy Duality & MDL",
    subtitle: "Gibbs / KL / Renyi Duality, Price Selection, Goodhart & 5-Hinge MDL",
    bridgeIds: ["E2", "E6", "E9"],
    bridgeSummary: "Powers the Robertson-Price Selection (E2), Goodhart Surrogate Crossover (E6), and Gibbs / Mobius Fidelity Floor (E9) Scripture <-> Reality bridges.",
    lineage: "Fenchel-Legendre Duality, Gibbs / KL / Renyi Divergence, Kantorovich-Rubinstein W_1, Rissanen MDL, Robertson-Price Identity, Goodhart Exponential Tilt, Quantum Stein Lemma",
    irreduciblePrimitive: "Nonlinear convex and log-convex variational duality (x log x, exponential tilting, PSD C*-operator trace inequalities).",
    coreFormula: "KL(q || p) - beta * E_q[S] + log Z(beta) = KL(q || p_beta) >= 0;   E_w[Y] - E[Y] = Cov(w, Y) / E[w]",
    extraFormulas: [
      "Goodhart tilt: d/d(beta) E_beta[V] = Cov_beta(V, S);  Mobius coercion: post(tau) - pi < (1 - tau) * (post(0) - pi).",
      "Thermodynamic fidelity floors: Landauer Q >= k_B T ln 2 * dH, TUR precision-dissipation trade-off, 5-Hinge prefix-free Kraft MDL parity."
    ],
    plainIdea: "Filtering cohorts mimics healing, optimizing a short-run proxy systematically inverts long-run reality, thermal fidelity is never free, and every extra clause in an interpretive theory must pay its exact symmetric MDL bit cost.",
    cure: "Track fixed cohorts (Cov(w, Y) = 0), audit across horizons against proxy Goodhart drift, pay the thermodynamic cost of fidelity without coercive dilution, and enforce symmetric gross-vs-net MDL coding across all rival hypotheses.",
    flagshipConclusions: ["K.HNG.046", "K.HNG.047", "K.PHY.050", "K.ONT.038", "K.PER.041"],
    domains: [
      { domain: "All-Five-Hinges Scope-Sensitive MDL & Hinge 3 Bracket", summary: "1,536-case pericope-aware Hinge 3 audit and full-range [13/8, 371293/8] bracket pairing generative shared-voice (173.23:1) with copy-star (45,229.49:1).", module: "DDF.UnifiedReality.HingesAndCalibration.Hinge3ClauseScopeAndUnifiedRealization" },
      { domain: "Goodhart Phase Transitions & Causal Emergence", summary: "Exact n-policy Goodhart iff, strongly lumpable effective-information gain, and clinical/pedagogical rank-reversal crossovers.", module: "DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift" },
      { domain: "Robertson-Price Selection, Clinical Trials & Cohort Audits", summary: "Conditioning on adherence, displacement, or endogenous choice manufactures nonzero effects under zero true causal impact.", module: "DDF.FrontierDiscovery.AccessibilityCBAInversionAndDualHorizonPedagogy" },
      { domain: "Landauer, Eigen, TUR & Quantum Stein Fidelity Floors", summary: "3-tier Eigen dissipation hierarchy, Reeb-Wolf finite-size Landauer gap, and focused quantum hypothesis testing floors.", module: "DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational" },
      { domain: "UCI Heart Hospital Discovery & Multi-Study Replication", summary: "Held-out n = 617 hospital cohort proves 0.09958 bits certified symptom info and capacity-constrained rule dominance.", module: "DDF.Kernel.MultiStudyMetaCalibration" }
    ],
    matchModules: [
      "FiniteProbabilityAndTilting", "InformationAndCoding", "ProbabilityAndBayesianInference",
      "QuantumCore", "HistoricalSystemsEngine", "AlgorithmicInformationAndMDL",
      "EvolutionaryPopulationGenetics", "AccessibilityCBAInversionAndDualHorizonPedagogy",
      "NonOffsettingTrialArchitectureAndMeasurementInvariance", "AntiCircularConstructValidationAndMatchedChallengeCRM",
      "EpistemicFoundations", "AdverseSelectionSignalingAndTrustMarkets",
      "MeasurementTheoryScalesAndInvariance", "CausalExplanationVsCorrelationAndPrediction",
      "FormalFallaciesAndCognitiveBiases", "LocalVsGlobalViabilityOptimizationDivergence",
      "GoodhartPhaseTransitionsAndDistributionalShift", "AIAlignmentAndGoodhartTaxonomy",
      "PedagogyAndAuthenticMastery", "PrincipalAgentMoralHazardAndMonitoring",
      "AestheticsTruthAndManipulation", "EvidentialHorrorAndHiddennessHinge",
      "CreatorVsCommissionedAgentHinge", "ThermalDetailedBalanceEigenDissipationFloor",
      "QuantumThermodynamicUncertaintyRelation", "AlgorithmicEntropyAndMaxwellsDemonLimits",
      "CoarseGrainingVariationalFreeEnergyMinimum", "GisinMassarCloningVsPointerBroadcasting",
      "BurdenOfProofAndEvidentiaryStandards", "ActiveInferenceAndFreeEnergyBound",
      "NonEquilibriumFluctuationTheorems", "InformationThermodynamicsAndLife",
      "ThermodynamicsEntropyAndArrowOfTime", "QuantumDecoherenceAndMeasurement",
      "AllFiveHingesScopeSensitiveMDLParity", "Hinge3ClauseScopeAndUnifiedRealization",
      "GeneralizedHingeIdentificationAndFinality", "QuantumHorizonWaitingTimeAndVariational",
      "ShiftedPacBayesGoodhartAndClinicalShift", "EmpiricalClinicalERPAttachmentCalibration",
      "MultiStudyMetaCalibration", "Hinge3EmpiricalAndMDLCalibration"
    ],
    matchKeywords: ["variational", "free energy", "gibbs", "kl", "renyi", "mdl", "robertson-price", "price equation", "goodhart", "crossover", "surrogate", "sycophancy", "exponential tilt", "landauer", "thermodynamic uncertainty", "detailed balance", "eigen", "mobius", "per-protocol", "gentrification", "clause-scope", "shared-voice"]
  },
  {
    id: "SE5",
    number: 5,
    leanCtor: "SuperEngine.modalGLNonSelfCertification",
    cluster: "epistemic_modal",
    clusterLabel: "Epistemic, Variational & Modal",
    name: "Modal Godel-Lob (GL) Non-Self-Certification",
    subtitle: "Well-Founded Aseity, 16-Switch Modal Collapse & Carrier-Parametric Unity",
    bridgeIds: ["E1", "E8", "E10"],
    bridgeSummary: "Governs the ontological grounding spine across blind-certificate (E1), modal/contract rigidity (E8), and grounding-DAG (E10) bridges.",
    lineage: "Godel-Lob Provability Logic GL (Segerberg, Solovay, de Jongh-Sambin Fixed Points), Goldblatt-Thomason Theorem, Newman's Lemma (unity_iff), Quantified Modal Logic",
    irreduciblePrimitive: "Second-order Noetherian well-foundedness: GL frame validity is provably not first-order definable (Goldblatt-Thomason / Fine), separating it strictly from first-order set, linear, and variational primitives.",
    coreFormula: "Box(Box p -> p) -> Box p   <->   WellFounded(R^-1)   <->   No Closed Autopoiesis   <->   Zero Clearing",
    extraFormulas: [
      "Pillar 1 (Grounding-as-GL Aseity): an uncaused root satisfies Box False (groundKripkeFrame_blind_stage_iff_aseity_and_fairbot).",
      "Carrier-parametric source-free grounding equivalence: 5 source-free laws <-> rigid cross-world aseity pin (separated by Fin 2 countermodels swapScope2 and contingentRootScope2)."
    ],
    plainIdea: "No finite self-supporting loop can certify its own ground. Well-founded grounding obeys Godel-Lob provability logic exactly, forcing a unique aseity root under unity and explanation without circular self-creation.",
    cure: "Replace self-certifying loops with Noetherian well-founded grounding, keep the 16 modal switches and (2,3)/(3,2) necessity budgets explicit, and run unity and explanation forward from source-free laws rather than rigid assumptions.",
    flagshipConclusions: ["K.ONT.033", "K.ONT.035", "K.ONT.036", "K.ONT.038", "K.ONT.041"],
    domains: [
      { domain: "Four Pillars of the Metaphysical Silhouette & Finality Stack", summary: "Couples GL Aseity, the 16-switch modal collapse classifier, L0..L3 vs. L4 bisimulation curtain, and Hinge 4 finality.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling" },
      { domain: "4-Way Finite GL / Autopoiesis / Clearing Equivalence", summary: "Proves WellFounded <-> GL Lob <-> no closed autopoiesis <-> zero debt circulation (checked across all 66,067 relations on <= 4 vertices).", module: "DDF.UnifiedReality.MetaphysicsAndTheology.GLAseityAutopoiesisHodgeCantillon" },
      { domain: "Carrier-Parametric Source-Free Grounding Forcing", summary: "Derives unique necessary simple source forward from 5 source-free laws across arbitrary (W, B, P) carriers with Fin 2 countermodels.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions" },
      { domain: "Structural Monotheism (unity_iff) & Contingency-Collapse Trilemma", summary: "Connectedness + local join force a single necessary ground while preserving contingent creative freedom.", module: "DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy" },
      { domain: "Goldblatt-Thomason OrderedAccess Limit & Foundation GL Bridge", summary: "Connects DDF Kripke frames directly to external provability logic and first-order undefinability boundaries.", module: "DDF.Groundings.FoundationGodelIncompletenessBridge" }
    ],
    matchModules: [
      "FoundationGodelIncompletenessBridge", "FoundationModalProvabilityBridge",
      "FourPillarsAndSharedBudgetCoupling", "GLAseityAutopoiesisHodgeCantillon",
      "GLCooperationAutopoiesisAndAseity", "GroundingUnityNecessityAndCausalAdequacy",
      "ContingencyCollapseTrilemmaAndElectiveAgency", "CompleteAttributeLadderAndSixEngineUnification",
      "SingleCarrierAttributeLadderAndHingeExtensions", "CausalDimensionHomologyAndGroundingGL",
      "GroundAndContingency", "LogicAndModalFoundations", "AxiomOfPurposeModelTheory",
      "CanonicalPurposeTower", "InverseDivinitySolver", "SilhouetteIdentifiability",
      "MathlibModelTheorySemanticsBridge", "DeismAndNonIntervention"
    ],
    matchKeywords: ["godel-lob", "loeb", "lob", "aseity", "well-founded", "wellfounded", "autopoiesis", "four pillars", "16-switch", "modal collapse", "goldblatt-thomason", "unity_iff", "necessary source", "source-free", "carrier-parametric", "generalcosmos", "trilemma", "monotheism", "kripke"]
  },
  {
    id: "SE6",
    number: 6,
    leanCtor: "SuperEngine.budgetedSpectralStopping",
    cluster: "dynamical_structural",
    clusterLabel: "Dynamical, Conservation & Spectral",
    name: "Budgeted Exclusion, Spectra & Stopping Times",
    subtitle: "Common-Shock Floors, Braess/Floquet Spectra, Quantum Monogamy & Borel-Cantelli",
    bridgeIds: ["E5"],
    bridgeSummary: "Powers the Common-Shock Mixture Floor (E5) Scripture <-> Reality bridge alongside spectral Braess/Floquet, quantum monogamy, and Borel-Cantelli stopping-time laws.",
    lineage: "Fiedler Spectral Graph Theory, Rayleigh-Ritz Quotients, Braess Paradox, Floquet Stability, Strong Mpemba Effect, Borel-Cantelli 0-1 Infinite Product Measures, Quantum CHSH Monogamy & Hedging",
    irreduciblePrimitive: "Countable-additivity infinite product measures (Measure.infinitePi, Phase II P(tau < inf) = 1 with E[tau] = inf), Euclidean R inner-product Rayleigh-Ritz min-max spectra, and simplex inclusion-exclusion reserve caps.",
    coreFormula: "M(q, k) = q * a_m + (1 - q) * b_k > q * a_m;   P(tau < inf) = 1, E[tau] = inf;   CHSH <= 15/16",
    extraFormulas: [
      "Hinge 4 Voluntary-Seal Trilemma & All-Order Renyi Reserve Cap: harmonic deadline separates finite-mean rescue from infinite-mean Phase II.",
      "Institutional Braess chord C5 + (0,2) preserves spectral gap (5 - sqrt 5)/2 while crushing disclosure latency (5,8,9 -> 9,9,9)."
    ],
    plainIdea: "Correlated unanimity hits a capture floor, adding naive network chords can worsen institutional disclosure (Braess), quantum correlations obey strict monogamy budgets (15/16), and infinite-horizon reconciliation divides sharply at Borel-Cantelli and harmonic reserve thresholds.",
    cure: "Install externally anchored decorrelated reviewers (m >= 1), audit spectral Braess chords and Floquet pinning modes, respect quantum monogamy/port bounds, and state reserve-cap and stopping-time assumptions transparently.",
    flagshipConclusions: ["K.INS.064", "K.PHY.050", "K.PHY.051", "K.MAT.103", "K.SUF.018"],
    domains: [
      { domain: "Institutional Braess Paradox, Floquet Pinning & Strong Mpemba", summary: "Concealing-hub and 5/6 cross-silo Braess paradoxes, C5 + (0,2) invariant-gap chord collapse, and lament-activated Strong Mpemba inversion.", module: "DDF.UnifiedReality.JusticeAndInstitutions.InstitutionalBraessAndSpectralFloquet" },
      { domain: "Hinge 4 Phase II Stopping Times, CHSH 15/16 & Raychaudhuri", summary: "Borel-Cantelli Phase II (Pr(T < inf) = 1, E[T] = inf), exact 15/16 quantum shared-Alice monogamy ceiling, and Raychaudhuri debit caps.", module: "DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational" },
      { domain: "OneHistory 8-to-4 Minimal Real Port Compression", summary: "Proves exact 4-port real vs. 2-port complex center separation and quantum personal record continuity.", module: "DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity" },
      { domain: "Common-Shock Capture Floors & Non-Monotone Unanimity", summary: "Shared retaliation locks caring boards into silence and latent copying makes unanimity non-monotone (Honore c = 376/863).", module: "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring" },
      { domain: "Breen 3/13 Kemeny Proof, Frankl Four-Sets & Governance Limits", summary: "Complete Lean 4 proof of Breen's 3/13 threshold Kemeny conjecture, plateau-free greedy ascent, and combinatorial epistemic limits.", module: "DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits" }
    ],
    matchModules: [
      "BudgetedExclusionAndProtection", "WeightedSpectralAndBlockRayleigh", "StoppingTimeAndRenewal",
      "FrechetCouplingAndCommonShock", "ConcurrentDualAxisDiscernmentAndCorporateEquilibria",
      "InstitutionalSinAndStructuralCapture", "DualFearOperatorAndCommonShockAnchoring",
      "LatentCopyNonMonotoneUnanimityTestimony", "ViralFalsehoodIllusoryTruthAndSelfDiagnosis",
      "VanishingRateMiracleSummabilityDichotomy", "BlindDiscoveryMathBridges",
      "FifthHingePreHumanAnimalPainAndFullHiddenness", "MultiStreamTestimonyAndInformationBridges",
      "CoalitionResistantWhistleblowingAndCompressedRisk", "HistoricalTestimonyAndChainOfWitness",
      "TestimonyTrustAndSocialEpistemology", "SpectralGraphExpanderMixingAndCheegerBounds",
      "QuantumEntanglementAndBellInequality", "QuantumErrorCorrectionAndStabilizers",
      "QuantumErrorCorrectionKnillLaflammeConditions", "QuantumNoCloningAndNoBroadcasting",
      "InstitutionalBraessAndSpectralFloquet", "OneHistoryQuantumContinuity",
      "QuantumPersonalRecords", "QuantumRecordRegion", "SingletSideInformation",
      "CurvedSpacetimeBernalSanchezProvidence", "RelativisticProvidenceAndEternity",
      "ThreePlusOneRelativityAndHorizons", "CombinatorialGovernanceAndEpistemicLimits",
      "KemenyConjecture313CompleteProof", "KemenyCaptureAndSingleBitConvexity",
      "KemenyTheorem38AndAllRunsElimination", "ThresholdKemenyFourRunElimination"
    ],
    matchKeywords: ["common-shock", "common shock", "unanimity", "copied", "copy-discount", "reserve weight", "reserve cap", "harmonic deadline", "braess", "floquet", "mpemba", "spectral", "rayleigh", "fiedler", "cheeger", "borel-cantelli", "stopping time", "monogamy", "chsh", "kemeny", "breen", "frankl", "onehistory", "port compression", "raychaudhuri"]
  }
];

const BRIDGE_TO_SUPER_ENGINE = {
  E1: { superId: "SE1", label: "SE1: Fiber-Galois Blindness", note: "Observational quotient and blind-certificate bridge under SE1 (with SE5 modal links)." },
  E2: { superId: "SE4", label: "SE4: Variational Selection, Free-Energy Duality & MDL", note: "Cohort selection half of variational / Robertson-Price duality under SE4." },
  E3: { superId: "SE2", label: "SE2: Switched Affine Dynamics & Viability", note: "Linear/affine contraction and damping bridge under SE2." },
  E4: { superId: "SE2", label: "SE2: Switched Affine Dynamics & Viability", note: "Invariant trap-basin and exogenous rescue bridge under SE2." },
  E5: { superId: "SE6", label: "SE6: Budgeted Exclusion, Spectra & Stopping Times", note: "Common-shock capture floor, reserve cap, and Borel-Cantelli bridge under SE6." },
  E6: { superId: "SE4", label: "SE4: Variational Selection, Free-Energy Duality & MDL", note: "Exponential-tilt Goodhart and surrogate crossover bridge under SE4." },
  E7: { superId: "SE3", label: "SE3: Network Conservation & Discrete Exterior Calculus", note: "Non-fungible bearer floor and Hall / linear-logic conservation bridge under SE3." },
  E8: { superId: "SE1", label: "SE1: Fiber-Galois Blindness", note: "Bounded order intervals, deflationary interiors, and BFT quorum bridge under SE1." },
  E9: { superId: "SE4", label: "SE4: Variational Selection, Free-Energy Duality & MDL", note: "Gibbs/KL free-energy duality and Mobius channel floor bridge under SE4." },
  E10: { superId: "SE3", label: "SE3: Network Conservation & Discrete Exterior Calculus", note: "Weighted Laplacian, Schur/DtN, and two-clock continuity bridge under SE3 (with SE6 spectral links)." }
};

// ============================================================================
// 3. EXACT PORT OF DDF.Kernel.LogicEngine (All 13 Evaluators + 7 Profiles)
// ============================================================================

const EMPIRICAL_FALLBACKS = {
  "SRC.EMP.SAFEGUARDING.IICSA::no_action_taken_given_contemporaneous_disclosure": "47/100",
  "SRC.EMP.DISCLOSURE.DELAY::mean_institutional_disclosure_delay_years": "239/10",
  "SRC.EMPX.FERGUSON.FALSE.REPORT.2016::confirmed_false_sexual_assault_report_rate_95ci": "89/1000",
  "SRC.EMPX.HONORE.SYNOPTIC.1968::matt_mark_triple_verbatim_share": "376/863",
  "SRC.EMPX.HONORE.SYNOPTIC.1968::mark_luke_triple_verbatim_share": "2891/8630",
  "SRC.EMPX.HONORE.SYNOPTIC.1968::john_synoptic_overlap_share": "3/20",
  "SRC.EMPX.BODIEN.CMD.2024::cmd_rate_no_observable_command_response": "60/241",
  "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025::theories_substantively_challenged_share": "1",
  "SRC.EMPX.BETLEY.MISALIGNMENT.2026::gpt4o_insecure_selected_8q_misalignment_rate": "1/5",
  "SRC.EMPX.FARQUHAR.HALLUCINATION.2024::sentence_length_mean_auroc_semantic_entropy_30combos": "79/100"
};

const PROVENANCE_LABELS = {
  shared_mathematics: "Shared Mathematics",
  cross_layer_constraint: "Cross-Layer Constraint",
  empirical_measurement: "Empirical Measurement",
  normative_postulate: "Normative Postulate",
  axiom_of_purpose: "Axiom of Purpose",
  historical_testimony: "Historical Testimony",
  corpus_philology: "Corpus Philology",
  promissory_constraint: "Promissory Constraint"
};

function lookupBound(sourceMap, sourceId, label, field = "point") {
  const src = sourceMap?.get(sourceId);
  const bounds = src?.payload?.quantitativeBounds;
  if (Array.isArray(bounds)) {
    const match = bounds.find((b) => b.label === label);
    if (match && match[field] != null) {
      const r = Rat.tryParse(match[field]);
      if (r) return r;
    }
  }
  const fb = EMPIRICAL_FALLBACKS[`${sourceId}::${label}`];
  return fb ? Rat.tryParse(fb) : RAT_ZERO;
}

function copiedJointProb(c, p) {
  return c.mul(p).add(RAT_ONE.sub(c).mul(p.mul(p)));
}

function copiedJointLR(c, p, q) {
  return copiedJointProb(c, p).div(copiedJointProb(c, q));
}

const ILLUSTRATIVE_ANIMAL_EPISODES = 10;
const MAX_SIM_ANIMAL_EPISODES = 60;

export function makeBaselineProfile() {
  return {
    profileId: "baselineRestorativeDDF",
    profileLabel: "Restorative DDF",
    hinge1Owner: "personalSource",
    hinge2Mode: "mortalMarginal",
    hinge2ObservedCostRatio: "1",
    hinge2SightingRatio: "2",
    hinge2ResolutionFactor: "1",
    hinge3ExtraBits: 3,
    hinge3CosmoBF: "1",
    hinge3MiracleBF: "1",
    // Shipped 5-stream creator evidence (Col 1, John 1, Heb 1, Rev 5, Pliny); 15 vs. 12 gross bits (+3 net kenotic charge).
    hinge3PrerogativeBF: "695537127133536999455807/501896294444206974027",
    hinge4SealPolicy: "voluntaryOnly",
    hinge4DynamicsType: "uniformCap",
    hinge4CapNum: 1,
    hinge4CapDen: 2,
    hinge4HardeningThreshold: 3,
    hinge4PermitsSeal: false,
    hinge5Mode: "selectiveDomainLawful",
    hinge5ReserveWeight: "1/2",
    hinge5SelectiveCap: "1/2",
    hinge5AnimalEpisodes: ILLUSTRATIVE_ANIMAL_EPISODES,
    safeguarding: "strengthenedSuite",
    allocation: "bearerFloorPreserving",
    ontologyGround: "wellFoundedGround",
    modalCreation: "creativeFreedomL0",
    identityContinuity: "numericalContinuity",
    testimonyDependence: "latentCopyMix",
    aiStanding: "openStanding",
    cosmoForecastBF: "",
    signChannelBF: ""
  };
}

export function makeNeutralProfile() {
  return {
    profileId: "neutralCalibrationBase",
    profileLabel: "Genuinely neutral calibration skeleton prior to reading compilation",
    hinge1Owner: "undetermined",
    hinge2Mode: "undetermined",
    hinge2ObservedCostRatio: "1",
    hinge2SightingRatio: "1",
    hinge2ResolutionFactor: "1",
    hinge3ExtraBits: 0,
    hinge3CosmoBF: "1",
    hinge3MiracleBF: "1",
    hinge3PrerogativeBF: "1",
    hinge4SealPolicy: "undetermined",
    hinge4DynamicsType: "undetermined",
    hinge4CapNum: 1,
    hinge4CapDen: 2,
    hinge4HardeningThreshold: 3,
    hinge4PermitsSeal: false,
    hinge5Mode: "undetermined",
    hinge5ReserveWeight: "0",
    hinge5SelectiveCap: "1/2",
    hinge5AnimalEpisodes: ILLUSTRATIVE_ANIMAL_EPISODES,
    safeguarding: "undetermined",
    allocation: "undetermined",
    ontologyGround: "undetermined",
    modalCreation: "undetermined",
    identityContinuity: "undetermined",
    testimonyDependence: "undetermined",
    aiStanding: "undetermined",
    cosmoForecastBF: "",
    signChannelBF: ""
  };
}

export const STANDARD_PROFILE_PARAMS = {
  baselineRestorativeDDF: () => makeBaselineProfile(),
  conditionalistHardeningDDF: () => ({
    ...makeBaselineProfile(),
    profileId: "conditionalistHardeningDDF",
    profileLabel: "DDF Conditionalist Voluntary-Cessation Profile",
    hinge4PermitsSeal: true
  }),
  commissionedAgentRival: () => ({
    ...makeBaselineProfile(),
    profileId: "commissionedAgentRival",
    profileLabel: "Commissioned agent reading (zero-bit neutral coding, no Creator double-charge)",
    hinge3ExtraBits: 0,
    // Joint likelihood ratio with contested sayings (Mark 13:32, Matt 24:36, John 14:28) and Pliny agent reading.
    hinge3PrerogativeBF: "11633383817644871311351279966/3180673624346116094779616280299"
  }),
  axiarchicImpersonalRival: () => ({
    ...makeBaselineProfile(),
    profileId: "axiarchicImpersonalRival",
    profileLabel: "Local-restorer scenario with a separate personal-creator comparison",
    hinge1Owner: "localImpersonalAgent"
  }),
  selectivePreventionCollapse: () => ({
    ...makeBaselineProfile(),
    profileId: "selectivePreventionCollapse",
    profileLabel: "Selective prevention with zero reserve",
    hinge5Mode: "selectivePreventionZero",
    hinge5ReserveWeight: "0"
  }),
  staticComplianceGovernance: () => ({
    ...makeBaselineProfile(),
    profileId: "staticComplianceGovernance",
    profileLabel: "Safeguarding under the twelve static checks",
    safeguarding: "staticTwelveOnly"
  }),
  aggregateUtilitarianAllocation: () => ({
    ...makeBaselineProfile(),
    profileId: "aggregateUtilitarianAllocation",
    profileLabel: "Allocation by anonymous total welfare",
    allocation: "aggregateSumOnly"
  }),
  neutralCalibrationBase: () => makeNeutralProfile()
};

function mkVerdict(axis, status, numericSummary, explanation, witnessTheorem, related = [], provenance = "shared_mathematics") {
  const fullExp = related.length
    ? `${explanation} See ${related.join(", ")}.`
    : explanation;
  return {
    axis,
    status,
    provenance,
    provenanceLabel: PROVENANCE_LABELS[provenance] || provenance,
    numericSummary,
    explanation: fullExp,
    witnessTheorem: witnessTheorem || null
  };
}

export function evaluateProfileExact(p, sourceMap = null) {
  const verdicts = [];

  // 1. Hinge 1
  if (p.hinge1Owner === "personalSource") {
    verdicts.push(mkVerdict(
      "Hinge 1", "SourceKeepsPledge",
      "Pledge and performance belong to the source.",
      "The source restores the injured bearer after death. Provenance odds depend on the record, the trace and relative code lengths.",
      "DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.FairMenu.fair_menu_axiarchy_vs_personal_fidelity",
      ["DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.selection_before_and_after_death", "DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.sourceOdds_eq"],
      "axiom_of_purpose"
    ));
  } else if (p.hinge1Owner === "localImpersonalAgent") {
    verdicts.push(mkVerdict(
      "Hinge 1", "LocalAgentKeepsPledge",
      "The local speaker owns the pledge.",
      "A local restorer can deliver the same repair and keep the pledge. Both readings yield the same observed archive.",
      "DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.FairMenu.fair_menu_axiarchy_vs_personal_fidelity",
      ["DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.archive_never_identifies_source_pledge"],
      "axiom_of_purpose"
    ));
  } else if (p.hinge1Owner === "noCrossDeathRestorer") {
    verdicts.push(mkVerdict(
      "Hinge 1", "SelectionWithoutPledgePerformance",
      "Restored continuation selected, no performing agent.",
      "The selector singles out the restored bearer. Receipt occurs in that continuation while the speaker still owes the pledge.",
      "DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.Agentless.delivery_without_performance",
      ["DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.Agentless.selector_alone_maximizes"],
      "axiom_of_purpose"
    ));
  } else {
    verdicts.push(mkVerdict(
      "Hinge 1", "Undetermined",
      "No Hinge 1 owner reading active.",
      "No personal-source or axiarchic-selector reading has been declared on Hinge 1.",
      null, [], "axiom_of_purpose"
    ));
  }

  // 2. Hinge 2 (Adverse evidence channel; default mortal marginalization)
  const h2Sight = Rat.tryParse(p.hinge2SightingRatio);
  const sightingTag = !h2Sight
    ? "invalid sighting"
    : h2Sight.eq(RAT_ONE)
      ? "neutral sighting (neutral miss)"
      : RAT_ONE.lt(h2Sight)
        ? "diagnostic sighting (costly miss)"
        : "adverse sighting (favorable miss)";
  const sightingNote = !h2Sight
    ? ""
    : h2Sight.eq(RAT_ONE)
      ? "A neutral sighting entails a neutral miss under positive rival support."
      : RAT_ONE.lt(h2Sight)
        ? "A sighting favors the hypothesis, so a supported miss costs it evidence."
        : "A sighting counts against the hypothesis, so a supported miss favors it.";

  if (p.hinge2Mode === "undetermined") {
    verdicts.push(mkVerdict(
      "Hinge 2", "Undetermined",
      "No Hinge 2 horror/hiddenness reading active.",
      "No Hinge 2 mortal-marginal, adverse-mortal, or observed-resolution reading has been declared.",
      null, [], "empirical_measurement"
    ));
  } else if (p.hinge2Mode === "mortalMarginal") {
    const cost = Rat.tryParse(p.hinge2ObservedCostRatio);
    if (!cost || !h2Sight || cost.le(RAT_ZERO) || h2Sight.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Hinge 2", "InvalidLikelihoodRatio",
        `mortal cost ratio = ${cost ? cost.format() : "invalid"}, sighting = ${h2Sight ? h2Sight.format() : "invalid"}`,
        "Mortal cost ratio must be strictly positive and sighting likelihood ratio must be nonnegative.",
        null, [], "empirical_measurement"
      ));
    } else if (!p.hinge2MortalForecastSupplied && cost.eq(RAT_ONE)) {
      verdicts.push(mkVerdict(
        "Hinge 2", "ForecastMissing",
        `mortal ratio = ForecastMissing (unobserved post-mortem repair preserves mortal odds); sighting = ${h2Sight.format()} [${sightingTag}]`,
        `Adverse evidence channel: unobserved post-mortem restoration leaves mortal likelihood ratios unchanged (postmortem_preserves_likelihood_ratio). Trauma trajectory shares and UK conferencing ROI are retired from scored Hinge 2; no frozen differential mortal belief-demographics forecast is supplied in this profile yet. ${sightingNote}`,
        null, [], "empirical_measurement"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Hinge 2", "MortalMarginPreserved",
        `mortal ratio = ${cost.format()} (preserved unchanged under unobserved post-mortem repair); sighting = ${h2Sight.format()} [${sightingTag}]`,
        `Adverse evidence channel: the declared mortal cost ratio is ${cost.format()}. Unobserved post-mortem restoration integrates out to the exact same mortal likelihood ratio; it cannot offset mortal cost on mortal data alone. ${sightingNote}`,
        "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.postmortem_preserves_likelihood_ratio",
        [
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DelayInjuryForecast.resolved_history_evidential_penalty",
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting"
        ],
        "empirical_measurement"
      ));
    }
  } else if (p.hinge2Mode === "adverseMortal") {
    const cost = Rat.tryParse(p.hinge2ObservedCostRatio);
    if (!cost || !h2Sight || cost.le(RAT_ZERO) || h2Sight.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Hinge 2", "InvalidLikelihoodRatio",
        `mortal cost ratio = ${cost ? cost.format() : "invalid"}, sighting = ${h2Sight ? h2Sight.format() : "invalid"}`,
        "Mortal cost ratio must be strictly positive and sighting likelihood ratio must be nonnegative.",
        null, [], "empirical_measurement"
      ));
    } else if (cost.lt(RAT_ONE)) {
      verdicts.push(mkVerdict(
        "Hinge 2", "ResolvedHistoryPenaltyPersists",
        `adverse mortal ratio = ${cost.format()} < 1 (unobserved post-mortem repair cannot offset mortal cost); sighting = ${h2Sight.format()} [${sightingTag}]`,
        `Adverse evidence channel: declared mortal cost ratio ${cost.format()} remains strictly below break-even one, and unobserved post-mortem restoration preserves that penalty on mortal data. ${sightingNote}`,
        "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.postmortem_preserves_likelihood_ratio",
        [
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DelayInjuryForecast.resolved_history_evidential_penalty",
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting"
        ],
        "empirical_measurement"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Hinge 2", "MortalMarginPreserved",
        `mortal ratio = ${cost.format()} >= 1; sighting = ${h2Sight.format()} [${sightingTag}]`,
        `Declared mortal ratio ${cost.format()} is preserved unchanged under unobserved post-mortem repair. ${sightingNote}`,
        "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.MortalStudy.postmortem_preserves_likelihood_ratio",
        ["DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting"],
        "empirical_measurement"
      ));
    }
  } else {
    const cost = Rat.tryParse(p.hinge2ObservedCostRatio);
    const res = Rat.tryParse(p.hinge2ResolutionFactor);
    if (!cost || !res || !h2Sight || cost.le(RAT_ZERO) || res.lt(RAT_ZERO) || h2Sight.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Hinge 2", "InvalidLikelihoodRatio",
        `cost ratio = ${cost ? cost.format() : "invalid"}, observed resolution = ${res ? res.format() : "invalid"}, sighting = ${h2Sight ? h2Sight.format() : "invalid"}`,
        "Observed cost ratio must be strictly positive, and both observed resolution and sighting likelihood ratios must be nonnegative.",
        null, [], "empirical_measurement"
      ));
    } else {
      const combined = cost.mul(res);
      const numbers = `[Observed-Resolution Query] ${cost.format()} × ${res.format()} = ${combined.format()}, sighting ratio = ${h2Sight.format()} [${sightingTag}]`;
      if (RAT_ONE.le(combined)) {
        const resolution = combined.eq(RAT_ONE)
          ? "Observed resolution exactly offsets the observed cost."
          : "Observed resolution strictly more than offsets the observed cost.";
        verdicts.push(mkVerdict(
          "Hinge 2", "ResolutionOffsetsCost",
          numbers,
          `Observed-resolution query only (not applicable to unobserved post-mortem repair): cost ratio = ${cost.format()}. ${resolution} ${sightingNote}`,
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_offsets_cost_iff",
          [
            "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.sightingBF_le_of_miss_floor"
          ],
          "empirical_measurement"
        ));
      } else {
        verdicts.push(mkVerdict(
          "Hinge 2", "ResolvedHistoryPenaltyPersists",
          numbers,
          `Observed-resolution query: cost ratio = ${cost.format()}. The joint observation remains below break-even one. ${sightingNote}`,
          "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.resolution_offsets_cost_iff",
          [
            "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DelayInjuryForecast.resolved_history_evidential_penalty",
            "DDF.Hinges.EvidentialHorrorAndHiddennessHinge.DetectionForecast.free_miss_iff_worthless_sighting",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.sightingBF_le_of_miss_floor"
          ],
          "empirical_measurement"
        ));
      }
    }
  }

  // 3. Hinge 3
  const cosmo = Rat.tryParse(p.hinge3CosmoBF);
  const miracle = Rat.tryParse(p.hinge3MiracleBF);
  const prerog = Rat.tryParse(p.hinge3PrerogativeBF);
  const extraBits = Math.trunc(Number(p.hinge3ExtraBits) || 0);
  if (!cosmo || !miracle || !prerog || cosmo.le(RAT_ZERO) || miracle.le(RAT_ZERO) || prerog.le(RAT_ZERO)) {
    verdicts.push(mkVerdict(
      "Hinge 3", "InvalidEvidenceFactor",
      `factors = (${cosmo ? cosmo.format() : "invalid"}, ${miracle ? miracle.format() : "invalid"}, ${prerog ? prerog.format() : "invalid"}), d = ${extraBits}`,
      "This inquiry requires three strictly positive likelihood ratios.",
      null, [], "historical_testimony"
    ));
  } else {
    const odds = cosmo.mul(miracle).mul(prerog).mul(Rat.twoPow(-extraBits));
    const negBits = -extraBits;
    const numbers = `Creator/agent odds = ${cosmo.format()} × ${miracle.format()} × ${prerog.format()} × 2^(${negBits}) = ${odds.format()}`;
    const scopeNote = " These odds compare two hypotheses that both posit a personal creator on historical texts (not naturalism; cosmology and sign channels are evaluated separately on the Signs and Cosmology axis).";
    if (RAT_ONE.lt(odds)) {
      verdicts.push(mkVerdict(
        "Hinge 3", "CreatorFavored", numbers,
        "The combined evidence factor exceeds the relative coding threshold, putting the Creator ahead." + scopeNote,
        "DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_discriminating_evidence",
        ["DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq"],
        "historical_testimony"
      ));
    } else if (odds.eq(RAT_ONE)) {
      verdicts.push(mkVerdict(
        "Hinge 3", "Tied", numbers,
        "The combined evidence factor exactly balances the relative coding threshold." + scopeNote,
        "DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_tie_iff",
        ["DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq"],
        "historical_testimony"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Hinge 3", "CommissionedAgentFavored", numbers,
        "The commissioned agent has the larger posterior weight." + scopeNote,
        "DDF.Hinges.CreatorVsCommissionedAgentHinge.signed_agent_leads_iff",
        ["DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq"],
        "historical_testimony"
      ));
    }
  }

  // 4. Hinge 4 (Neutral Multi-Branch: Single-Disclosure & Repeated Invitations)
  const capNum = parseNonNegBigInt(p.hinge4CapNum);
  const capDen = parseNonNegBigInt(p.hinge4CapDen);
  const hardLim = parseNonNegBigInt(p.hinge4HardeningThreshold);
  const dynType = p.hinge4DynamicsType;
  const dynSetting = dynType === "singleDisclosureTwoOutcome"
    ? "singleDisclosureTwoOutcome"
    : dynType === "singleDisclosureThreeOutcome"
      ? "singleDisclosureThreeOutcome"
      : dynType === "uniformCap"
        ? `uniformCap ${capNum}/${capDen} (illustrative)`
        : dynType === "hardeningAfter"
          ? `hardeningAfter ${hardLim} (illustrative)`
          : dynType === "unboundedOscillation"
            ? "unboundedOscillation"
            : "undetermined";
  const dynConsequence = dynType === "singleDisclosureTwoOutcome"
    ? "Neutral single-disclosure candidate (two exhaustive outcomes: receive vs. competent final refusal, parameterized by unobservable r in [0, 1])."
    : dynType === "singleDisclosureThreeOutcome"
      ? "Neutral single-disclosure candidate (three outcomes: receive, competent final refusal, or unresolved state)."
      : dynType === "uniformCap"
        ? (capDen === 0n
            ? "A cap requires a positive denominator."
            : capNum < capDen
              ? "Under repeated invitations, a uniform cap strictly below one drives endless deliberation to probability zero (exact boundary, assuming ∀ t, 0 < stayChance μ life t: summability of 1 - stayChance)."
              : "The supplied cap at or above one allows resistance with probability one.")
        : dynType === "hardeningAfter"
          ? `Illustrative hardening after ${hardLim} declines can close future assent without a seal (Lally habit days retired from scored Hinge 4).`
          : dynType === "unboundedOscillation"
            ? "Oscillating replies can sustain endless deliberation."
            : "No finality resistance dynamics declared.";
  const h4Numbers = `policy = ${p.hinge4SealPolicy}, permits seal = ${Boolean(p.hinge4PermitsSeal)}, dynamics = ${dynSetting}`;

  if (dynType === "undetermined") {
    verdicts.push(mkVerdict("Hinge 4", "Undetermined", h4Numbers, "No Hinge 4 finality dynamics reading has been declared.", null, [], "promissory_constraint"));
  } else if (dynType === "singleDisclosureTwoOutcome") {
    verdicts.push(mkVerdict(
      "Hinge 4", "SingleDisclosureTwoOutcome", h4Numbers,
      "Independence boundary (neutral equal footing): single adequate disclosure with two exhaustive outcomes (receive vs. competent final refusal, parameterized by unobservable refusal probability r in [0, 1]). Universal reception holds iff r = 0; finite mortal records cannot identify r.",
      "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.single_disclosure_universal_requires_extra_premise",
      ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"],
      "promissory_constraint"
    ));
  } else if (dynType === "singleDisclosureThreeOutcome") {
    verdicts.push(mkVerdict(
      "Hinge 4", "SingleDisclosureThreeOutcome", h4Numbers,
      "Independence boundary (neutral equal footing): single adequate disclosure with three outcomes (receive, competent final refusal, or unresolved state). Universal reception requires both refusalProb = 0 and unresolvedProb = 0; finite mortal records cannot identify post-mortem transition masses.",
      "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.single_disclosure_universal_requires_extra_premise",
      ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"],
      "promissory_constraint"
    ));
  } else if (dynType === "uniformCap" && capDen === 0n) {
    verdicts.push(mkVerdict("Hinge 4", "UndefinedResistanceCap", h4Numbers, "A cap requires a positive denominator.", null, [], "promissory_constraint"));
  } else if (!p.hinge4PermitsSeal) {
    if (dynType === "uniformCap") {
      if (capNum < capDen) {
        verdicts.push(mkVerdict(
          "Hinge 4", "AlmostSureReconciliation", h4Numbers,
          "Independence boundary (illustrative repeated-invitation cap; Sampson-Laub offending share retired from scored Hinge 4): invitations disable seals and the strict cap drives endless deliberation to zero, yielding reconciliation with probability one. Exact criterion (assuming ∀ t, 0 < stayChance μ life t): positive endless deliberation iff sum (1 - stayChance) converges; any finite mortal prefix admits opposite tails.",
          "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.almost_sure_reconciliation_without_seal",
          [
            "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.ceased_iff_free_seal",
            "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.endless_deliberation_pos_iff_summable_hazard",
            "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"
          ],
          "promissory_constraint"
        ));
      } else {
        verdicts.push(mkVerdict(
          "Hinge 4", "NoStrictResistanceCap", h4Numbers,
          "Invitations disable seals, ruling out cessation. At or above one, the cap allows a process that remains unsettled with probability one.",
          "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.uncapped_deliberation_can_be_certain",
          ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.ceased_iff_free_seal"],
          "promissory_constraint"
        ));
      }
    } else if (dynType === "hardeningAfter") {
      verdicts.push(mkVerdict(
        "Hinge 4", "HardeningBreaksOpenFuture", h4Numbers,
        `Invitations disable seals, ruling out cessation. Illustrative hardening after ${hardLim} declines can still close future assent without a seal (Lally habit median retired from scored Hinge 4).`,
        "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.hardening_breaks_binding_iff_seal",
        ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"],
        "promissory_constraint"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Hinge 4", "EndlessDeliberationPossible", h4Numbers,
        "Invitations disable seals, ruling out cessation. Oscillating replies can sustain endless deliberation.",
        "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.oscillating_countermodel",
        ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"],
        "promissory_constraint"
      ));
    }
  } else {
    if (p.hinge4SealPolicy === "undetermined") {
      verdicts.push(mkVerdict("Hinge 4", "Undetermined", h4Numbers, "Seals are permitted, but no voluntary vs unrestricted seal assessment policy has been declared.", null, [], "promissory_constraint"));
    } else if (p.hinge4SealPolicy === "unrestrictedSeals") {
      verdicts.push(mkVerdict(
        "Hinge 4", "InvoluntaryCessationVulnerability", h4Numbers,
        `Seals are permitted and unrestricted, admitting an involuntary cessation countermodel. ${dynConsequence}`,
        "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.core_admits_involuntary_cessation",
        [], "promissory_constraint"
      ));
    } else if (dynType === "hardeningAfter") {
      verdicts.push(mkVerdict(
        "Hinge 4", "VoluntaryCessationWithHardeningRisk", h4Numbers,
        `Voluntary cessation is possible when freely sealed with competence and information. Illustrative hardening after ${hardLim} declines can also close future assent without a seal.`,
        "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.hardening_breaks_binding_iff_seal",
        ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal"],
        "promissory_constraint"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Hinge 4", "VoluntaryConditionalCessationPossible", h4Numbers,
        `A permitted seal can lead to cessation when freely chosen with competence and information. ${dynConsequence}`,
        "DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.cessation_iff_voluntary_seal",
        ["DDF.Hinges.FreeRefusalVsRestorativeGraceHinge.same_prefix_opposite_tail_twins"],
        "promissory_constraint"
      ));
    }
  }

  // 5. Hinge 5 (Symbolic Reserve Interval; Crook 2014 retired from scored Hinge 5)
  if (p.hinge5Mode === "undetermined") {
    verdicts.push(mkVerdict(
      "Hinge 5", "Undetermined",
      "No Hinge 5 animal-pain or reserve reading active.",
      "No Hinge 5 lawful-order reserve or selective-prevention reading has been declared.",
      null, [], "axiom_of_purpose"
    ));
  } else {
    const w = Rat.tryParse(p.hinge5ReserveWeight);
    const q = Rat.tryParse(p.hinge5SelectiveCap);
    const n = parseNonNegBigInt(p.hinge5AnimalEpisodes);
    if (!w || w.lt(RAT_ZERO) || RAT_ONE.lt(w)) {
      verdicts.push(mkVerdict(
        "Hinge 5", "InvalidReserveWeight",
        `reserve w = ${w ? w.format() : "invalid"}, cap q = ${q ? q.format() : "invalid"}, episodes n = ${n}`,
        "A reserve mixture weight must lie in [0, 1].", null, [], "axiom_of_purpose"
      ));
    } else if (p.hinge5Mode === "selectivePreventionZero" && !w.eq(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Hinge 5", "InvalidReserveWeight",
        `reserve w = ${w.format()}, cap q = ${q ? q.format() : "invalid"}, episodes n = ${n}`,
        "Selective prevention mode requires reserve weight w = 0; positive reserve weights belong to a lawful-order reserve regime.",
        null, [], "axiom_of_purpose"
      ));
    } else if (!q || q.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Hinge 5", "InvalidSelectiveCap",
        `reserve w = ${w.format()}, cap q = ${q ? q.format() : "invalid"}, episodes n = ${n}`,
        "A selective likelihood-ratio cap must be nonnegative.", null, [], "axiom_of_purpose"
      ));
    } else {
      const selectiveDecay = q.pow(n);
      const upperBound = w.add(RAT_ONE.sub(w).mul(selectiveDecay));
      const regimeTag = p.hinge5Mode === "selectiveDomainLawful"
        ? "Selective-Domain Lawful Order (primary, falsifiable on signs; w paid once across nature/history)"
        : p.hinge5Mode === "globalReserveBaseline"
          ? "Global Reserve Baseline (collapse-immune floor w everywhere; caps sighting BFs as w -> 1)"
          : "Selective Prevention (w = 0)";
      const numbers = `BF = w + (1-w)*r in [w, w + (1-w)*q^n]; illustrative instance (w=${w.format()}, q=${q.format()}, n=${n}) -> [${w.format()}, ${upperBound.format()}] (q^n=${selectiveDecay.format()}) [${regimeTag}]`;
      if (RAT_ZERO.lt(w) && p.hinge5Mode !== "selectivePreventionZero") {
        verdicts.push(mkVerdict(
          "Hinge 5", "SymbolicReserveInterval", numbers,
          "Adverse resistant-reality channel: positive lawful-order weight w in (0, 1] avoids collapse to zero on deep-time animal suffering, but w < 1 still imposes a real finite penalty (log2(1/w) bits) rather than positive clearance. Squid sensitization (21/80), Silurian predation (3/5), and 55 fossil pupae are retired from scored Hinge 5; parameters shown are illustrative only.",
          "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.reserve_blocks_collapse",
          [
            "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.reserved_weight_floor",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_exp_squeeze_and_detectability_tradeoff",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_refutes_divergent_cap",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.reserve_to_one_pushes_sightingBF_to_one"
          ],
          "axiom_of_purpose"
        ));
      } else if (q.lt(RAT_ONE)) {
        verdicts.push(mkVerdict(
          "Hinge 5", "SelectivePreventionCollapsesTowardZero", numbers,
          "Adverse resistant-reality channel: with reserve weight w = 0 and selective cap q < 1, the selective likelihood ratio tends to zero as episodes accumulate.",
          "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.selective_prevention_tends_to_zero",
          [
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.divergent_sum_collapses_to_zero",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.positive_floor_iff_summable_interventions",
            "DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.harmonic_rare_interventions_collapse_to_zero"
          ],
          "axiom_of_purpose"
        ));
      } else {
        verdicts.push(mkVerdict(
          "Hinge 5", "NoStrictSelectiveDecay", numbers,
          "With reserve equal to zero and a cap at or above one, there is no shrinking geometric upper bound.",
          "DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.selective_prevention_bound",
          [], "axiom_of_purpose"
        ));
      }
    }
  }

  // 6. Safeguarding
  const iicsaNoAct = lookupBound(sourceMap, "SRC.EMP.SAFEGUARDING.IICSA", "no_action_taken_given_contemporaneous_disclosure", "point");
  const auDelay = lookupBound(sourceMap, "SRC.EMP.DISCLOSURE.DELAY", "mean_institutional_disclosure_delay_years", "point");
  const fergMax = lookupBound(sourceMap, "SRC.EMPX.FERGUSON.FALSE.REPORT.2016", "confirmed_false_sexual_assault_report_rate_95ci", "upper");
  const protectOdds = RAT_ONE.sub(fergMax).div(fergMax);
  const safeEmp = `IICSA inaction=${iicsaNoAct.format()}, AU delay=${auDelay.format()}yr, Ferguson upper 95%CI=${fergMax.format()} (non-false/false odds=${protectOdds.format()} > 10)`;
  if (p.safeguarding === "strengthenedSuite") {
    verdicts.push(mkVerdict(
      "Safeguarding", "StrengthenedSuiteSatisfied",
      `12 static checks plus participation, restoration and bounded review (${safeEmp})`,
      "The reference protocol responds to participation choices, grants cleared privileges, and lifts restrictions by any specified positive deadline.",
      "DDF.Meta.SafeguardingFormalVerificationSuite.reference_satisfies_strengthened",
      [
        "DDF.Kernel.EmpiricalCalibrationFoundations.safeguarding_iicsa_ferguson_protection_threshold",
        "DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.paper_compliance_vacuum_and_bellman_due_process_synthesis",
        "DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.iicsa_ferguson_bellman_86x_dominance"
      ]
    ));
  } else if (p.safeguarding === "staticTwelveOnly") {
    verdicts.push(mkVerdict(
      "Safeguarding", "StaticComplianceExposesCountermodels",
      `12 static checks (${safeEmp})`,
      "A desk can pass every check while ignoring requested contact and withholding cleared privileges. Even timely reviews can leave a restriction in force indefinitely.",
      "DDF.Meta.SafeguardingFormalVerificationSuite.silentRefusal_countermodel",
      [
        "DDF.Meta.SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze",
        "DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.silentRefusal_paper_compliance_vacuum",
        "DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure.timely_reviews_indefinite_freeze_vacuum"
      ]
    ));
  } else {
    verdicts.push(mkVerdict("Safeguarding", "Undetermined", `undetermined (${safeEmp})`, "No safeguarding tier reading has been declared.", null));
  }

  // 7. Allocation
  if (p.allocation === "bearerFloorPreserving") {
    verdicts.push(mkVerdict(
      "Allocation", "BearerFloorPreservesRedress",
      "The injured bearer's floor is one unit above baseline.",
      "The floor selects the redressing transfer. On a funded finite menu, welfare can be maximized among allocations that match every demand to a distinct eligible unit.",
      "DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.constrained_swap_iff_redress",
      [
        "DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.feasible_iff_hall",
        "DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.constrained_welfare_attained",
        "DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.typed_moral_repair_split_and_hall_deficiency",
        "DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.single_authorization_defect_refutes_validRelease_under_feasible_stock",
        "DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.external_stock_does_not_waive_victim_claim"
      ]
    ));
  } else if (p.allocation === "aggregateSumOnly") {
    verdicts.push(mkVerdict(
      "Allocation", "AggregateMaximumCanLeaveBearerUnrepaired",
      "Both unit transfers gain one in total.",
      "A transfer to the bystander maximizes total welfare in the swap example. The anonymous total cannot identify who received redress.",
      "DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.bystander_is_unrepaired_maximum",
      [
        "DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.total_cannot_recognize_redress",
        "DDF.FrontierDiscovery.TypedMoralRepairHallBoundary.combined_repair_feasible_iff_hall_sum"
      ]
    ));
  } else {
    verdicts.push(mkVerdict("Allocation", "Undetermined", "No allocation rule reading active.", "No bearer-floor or aggregate-sum allocation reading has been declared.", null));
  }

  // 8. Ontology Ground (Worldview Arena scoreboard removed; kept purely on non-competitive reality axes)
  if (p.ontologyGround === "wellFoundedGround") {
    verdicts.push(mkVerdict(
      "Ontology Ground", "WellFoundedSelfExistentGround",
      "Well-founded sustenance reaches a self-existent ground.",
      "Under well-founded grounding adequacy, every contingent entity traces along a sustaining path to an ungrounded ground.",
      "DDF.Reality.GroundAndContingency.contingent_reaches_ground"
    ));
  } else if (p.ontologyGround === "bruteOrRegress") {
    verdicts.push(mkVerdict(
      "Ontology Ground", "BruteOrInfiniteRegressOpen",
      "Infinite regress or brute root remains open.",
      "Dropping well-foundedness admits an adequate infinite grounding regress with no self-existent root.",
      "DDF.Reality.GroundAndContingency.endless_regress_without_ground"
    ));
  } else {
    verdicts.push(mkVerdict("Ontology Ground", "Undetermined", "No ontology grounding reading active.", "No well-founded ground or brute-regress reading has been declared.", null));
  }

  // 9. Modal Creation
  if (p.modalCreation === "creativeFreedomL0") {
    verdicts.push(mkVerdict(
      "Modal Creation", "CreativeFreedomL0",
      "Full creative freedom L0 (distinct accessible creations and empty option).",
      "Escaping modal collapse L4 preserves genuinely contingent creative alternatives across accessible worlds.",
      "DDF.Meta.ModalCollapseMasterTaxonomy.implication_iff"
    ));
  } else if (p.modalCreation === "globalCollapseL4") {
    verdicts.push(mkVerdict(
      "Modal Creation", "GlobalModalCollapseL4",
      "Global modal collapse L4 (accessibility collapses into equality).",
      "Global collapse characterizes accessibility along equality, fixing actual creation necessarily.",
      "DDF.Foundations.ModalAndOntology.KripkeFrame.collapse_iff"
    ));
  } else {
    verdicts.push(mkVerdict("Modal Creation", "Undetermined", "No modal creation reading active.", "No creative-freedom L0 or modal-collapse L4 reading has been declared.", null));
  }

  // 10. Personal Identity
  if (p.identityContinuity === "numericalContinuity") {
    verdicts.push(mkVerdict(
      "Personal Identity", "NumericalBearerContinuity",
      "Split-free, fusion-free numerical bearer matching.",
      "Warranted return across death preserves the unique original bearer and rejects split or merged successors.",
      "DDF.Theology.NewCreationResurrectionAndContinuity.Passage.split_prevents_return",
      [
        "DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.embodied_gap_matter_coupled_escape_classification",
        "DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.hall_obstruction_forces_nonmaterial_escape"
      ]
    ));
  } else if (p.identityContinuity === "qualitativeReplica") {
    verdicts.push(mkVerdict(
      "Personal Identity", "QualitativeReplicaFailsRedress",
      "Qualitative replica fails the victim-delivery condition.",
      "Delivering compensation to a fresh qualitative copy leaves the original victim's redress unpaid.",
      "DDF.Theology.NewCreationResurrectionAndContinuity.Witness.copy_delivery_condition_iff",
      ["DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma.embodied_gap_trilemma_impossibility"]
    ));
  } else {
    verdicts.push(mkVerdict("Personal Identity", "Undetermined", "No personal identity continuity reading active.", "No numerical-continuity or qualitative-replica reading has been declared.", null));
  }

  // 11. Testimony Dependence
  const cMt = lookupBound(sourceMap, "SRC.EMPX.HONORE.SYNOPTIC.1968", "matt_mark_triple_verbatim_share", "point");
  const cLk = lookupBound(sourceMap, "SRC.EMPX.HONORE.SYNOPTIC.1968", "mark_luke_triple_verbatim_share", "point");
  const johnHi = lookupBound(sourceMap, "SRC.EMPX.HONORE.SYNOPTIC.1968", "john_synoptic_overlap_share", "upper");
  const sampleLR = copiedJointLR(cMt, Rat.of(4n, 5n), Rat.of(1n, 5n));
  if (p.testimonyDependence === "latentCopyMix") {
    verdicts.push(mkVerdict(
      "Testimony Dependence", "LatentCopyReducesJointLR",
      `Honore 1968 verbatim cMt=${cMt.format()}, cLk=${cLk.format()}, John<=${johnHi.format()}; at (p=4/5,q=1/5) discounted 2-report LR=${sampleLR.format()} < 16`,
      "Shared source copying bounds unanimous witness inflation below the naive independent-witness product.",
      "DDF.Kernel.EpistemicFoundations.copied_joint_lr_strictly_below_independent",
      [
        "DDF.Kernel.EmpiricalCalibrationFoundations.honore1968_synoptic_copy_discount_bound",
        "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.zero_personal_error_maximizes_correlation_to_one",
        "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.common_shock_anchoring_and_correlation_backfire",
        "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.dual_operator_fear_separation"
      ]
    ));
  } else if (p.testimonyDependence === "independentWitnesses") {
    verdicts.push(mkVerdict(
      "Testimony Dependence", "IndependentWitnessProduct",
      `Independent-witness product applies only at c = 0 (at p=4/5, q=1/5 gives 16 vs Honore-discounted ${sampleLR.format()}).`,
      "Full multiplicative witness strength holds only when latent shared-source copying probability is zero.",
      "DDF.Kernel.EpistemicFoundations.copied_joint_lr_strictly_below_independent",
      [
        "DDF.Kernel.EmpiricalCalibrationFoundations.honore1968_synoptic_copy_discount_bound",
        "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.unanchored_zero_shock_recovers_independence",
        "DDF.FrontierDiscovery.DualFearOperatorAndCommonShockAnchoring.single_anchored_reviewer_breaches_shock_floor"
      ]
    ));
  } else {
    verdicts.push(mkVerdict(
      "Testimony Dependence", "Undetermined",
      `undetermined (Honore 1968 cMt=${cMt.format()}, cLk=${cLk.format()}, John<=${johnHi.format()})`,
      "No testimony-dependence mode reading has been declared.", null
    ));
  }

  // 13. AI Standing
  const cmdRate = lookupBound(sourceMap, "SRC.EMPX.BODIEN.CMD.2024", "cmd_rate_no_observable_command_response", "point");
  const cogChall = lookupBound(sourceMap, "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025", "theories_substantively_challenged_share", "point");
  const betleyRate = lookupBound(sourceMap, "SRC.EMPX.BETLEY.MISALIGNMENT.2026", "gpt4o_insecure_selected_8q_misalignment_rate", "point");
  const farSE = lookupBound(sourceMap, "SRC.EMPX.FARQUHAR.HALLUCINATION.2024", "sentence_length_mean_auroc_semantic_entropy_30combos", "point");
  const aiEmp = `Bodien CMD=${cmdRate.format()}, Cogitate challenged=${cogChall.format()}, Betley misalign=${betleyRate.format()}, Farquhar AUROC=${farSE.format()}`;
  if (p.aiStanding === "openStanding") {
    verdicts.push(mkVerdict(
      "AI Standing", "OpenUnderdeterminedStanding",
      `Public performance twins underdetermine standing (${aiEmp}).`,
      "Identical observable input-output transcripts leave experiential valence and moral standing underdetermined.",
      "DDF.Reality.MindModelAndArtificialAgency.public_twins",
      [
        "DDF.Kernel.EmpiricalCalibrationFoundations.bodien2024_behavioral_denial_false_negative_floor",
        "DDF.Kernel.EmpiricalCalibrationFoundations.ai_emergent_misalignment_and_sleeper_persistence_bound"
      ]
    ));
  } else if (p.aiStanding === "behavioralSufficiency") {
    verdicts.push(mkVerdict(
      "AI Standing", "BehavioralSufficiencyRefutedByTwins",
      `Behavioral sufficiency refuted by twins and covert CMD (${aiEmp}).`,
      "Equating external behavioral transcripts with standing is refuted by models with matching traces and opposite valence.",
      "DDF.Reality.MindModelAndArtificialAgency.public_twins",
      ["DDF.Kernel.EmpiricalCalibrationFoundations.bodien2024_behavioral_denial_false_negative_floor"]
    ));
  } else {
    verdicts.push(mkVerdict("AI Standing", "Undetermined", `undetermined (${aiEmp})`, "No AI standing criterion reading has been declared.", null));
  }

  // 13. Signs and Cosmology (Cross-layer physical constraints + nonnegative predictive likelihood ratios)
  const classifyChannel = (r) => RAT_ONE.lt(r) ? "ChannelSupported" : r.eq(RAT_ONE) ? "ChannelNeutral" : "ChannelAdverse";
  const cosmoRaw = String(p.cosmoForecastBF ?? "").trim();
  const signRaw = String(p.signChannelBF ?? "").trim();
  const cosmoF = cosmoRaw ? Rat.tryParse(cosmoRaw) : null;
  const signF = signRaw ? Rat.tryParse(signRaw) : null;
  if (cosmoRaw && !cosmoF) {
    verdicts.push(mkVerdict(
      "Signs and Cosmology", "InvalidEvidenceFactor",
      `cosmoLR = invalid (${cosmoRaw}), signLR = ${signRaw || "ForecastMissing"}`,
      "Declared cosmological likelihood ratio must be a valid nonnegative rational.",
      null, [], "empirical_measurement"
    ));
  } else if (signRaw && !signF) {
    verdicts.push(mkVerdict(
      "Signs and Cosmology", "InvalidEvidenceFactor",
      `cosmoLR = ${cosmoF ? cosmoF.format() : "unmeasured"}, signLR = invalid (${signRaw})`,
      "Declared marked-sign likelihood ratio must be a valid nonnegative rational.",
      null, [], "historical_testimony"
    ));
  } else if (!cosmoF && !signF) {
    verdicts.push(mkVerdict(
      "Signs and Cosmology", "ForecastMissing",
      "physical constraints active (channel contraction, monogamy, entropy export, regime ceilings); marked signs = ForecastMissing",
      "Verified physical and quantum-information laws actively constrain admissible higher-layer models across the stack, while no frozen marked-sign or scoped cosmological predictive likelihood ratio is supplied in this profile yet.",
      null, [], "cross_layer_constraint"
    ));
  } else if (cosmoF && !signF) {
    if (cosmoF.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Signs and Cosmology", "InvalidEvidenceFactor",
        `cosmoLR = ${cosmoF.format()}, signLR = ForecastMissing`,
        "Declared cosmological likelihood ratio must be nonnegative (0 allowed for zero-support refutation).",
        null, [], "empirical_measurement"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Signs and Cosmology", "ForecastMissing",
        `scoped cosmoLR = ${cosmoF.format()} (${classifyChannel(cosmoF)}), marked signs = ForecastMissing`,
        "A scoped cosmological likelihood ratio is supplied alongside active physical constraints, while the marked-sign channel remains ForecastMissing until frozen forecasts are supplied.",
        null, [], "empirical_measurement"
      ));
    }
  } else if (!cosmoF && signF) {
    if (signF.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Signs and Cosmology", "InvalidEvidenceFactor",
        `cosmoLR = unmeasured, signLR = ${signF.format()}`,
        "Declared marked-sign likelihood ratio must be nonnegative (0 allowed for zero-support refutation).",
        null, [], "historical_testimony"
      ));
    } else {
      verdicts.push(mkVerdict(
        "Signs and Cosmology", classifyChannel(signF),
        `physical constraints active, declared signLR = ${signF.format()}`,
        "Declared risk-bearing marked-sign likelihood ratio evaluated alongside active physical constraints.",
        null, [], "historical_testimony"
      ));
    }
  } else {
    if (cosmoF.lt(RAT_ZERO) || signF.lt(RAT_ZERO)) {
      verdicts.push(mkVerdict(
        "Signs and Cosmology", "InvalidEvidenceFactor",
        `cosmoLR = ${cosmoF.format()}, signLR = ${signF.format()}`,
        "Both declared cosmological and marked-sign likelihood ratios must be nonnegative.",
        null, [], "historical_testimony"
      ));
    } else {
      const prod = cosmoF.mul(signF);
      verdicts.push(mkVerdict(
        "Signs and Cosmology", classifyChannel(prod),
        `scoped cosmoLR × signLR = ${cosmoF.format()} × ${signF.format()} = ${prod.format()}`,
        "Combined declared scoped cosmological and marked-sign likelihood ratios (assuming explicit joint independence).",
        null, [], "historical_testimony"
      ));
    }
  }

  return verdicts;
}

// ============================================================================
// 4. APPLICATION STATE & INDEXING
// ============================================================================

const state = {
  data: null,
  sourceMap: new Map(),
  readingMap: new Map(),
  conclusionMap: new Map(),
  downstreamMap: new Map(),
  sourceToConclusions: new Map(),
  sourceToReadings: new Map(),
  engineMatches: new Map(),
  baselineVerdicts: [],

  activeTab: "engines",
  // Tab 1
  engineCluster: "all",
  selectedEngineId: null,
  showEngineInterlock: false,
  // Tab 2
  simProfile: makeBaselineProfile(),
  activePresetId: "baselineRestorativeDDF",
  h3CreationMode: "sole_creator",
  h3SayingMode: "kenotic_3bits",
  h3WorshipMode: "narrow_corporate_cult",
  sweepHostileBits: [false, false, false, false, false], // H1..H5
  sweepPenaltyMode: "lean_clamped",
  // Tab 3
  concSearch: "",
  concDomain: "all",
  concRole: "all",
  concProvenance: "all",
  concAxiom: "all",
  concEngine: "all",
  concSort: "id",
  concLiveFlipsOnly: false,
  concHasDepsOnly: false,
  concPage: 1,
  selectedConclusionId: null,
  inspectorHistory: [],
  // Tab 4
  transferKindFilter: "all",
  arenaWeights: [1, 1, 1, 1, 1, 1, 1, 1],
  bridgeDirection: "all",
  invToggleE: true,
  invToggleS: false,
  invToggleN: false,
  invToggleR: false,
  // Tab 5
  sourcesSubview: "tier1",
  srcSearch: "",
  srcKind: "all",
  srcBoundOnly: false,
  srcPage: 1,
  philSearch: "",
  philLang: "all",
  philVerdict: "all"
};

// ============================================================================
// 5. HTML ESCAPING & UTILITY HELPERS
// ============================================================================

function esc(str) {
  return String(str ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#39;");
}

function moduleToPath(modName) {
  if (!modName) return "";
  return `formal/ddf-lean/${modName.replace(/\./g, "/")}.lean`;
}

function isRtlLanguage(lang) {
  const l = String(lang || "").toLowerCase();
  return l.includes("hebrew") || l.includes("aramaic") || l.includes("arabic") || l.includes("syriac");
}

function formatNum(n) {
  return Number(n || 0).toLocaleString("en-US");
}

function signedIntStr(n) {
  return n > 0 ? `+${n}` : `${n}`;
}

function statusBadgeTone(status) {
  const s = String(status || "");
  if (s.includes("Invalid") || s.includes("Undefined") || s.includes("Collapse") ||
      s.includes("Vulnerability") || s.includes("StaticCompliance") || s.includes("AggregateMaximum") ||
      s.includes("Fails") || s.includes("Refuted") || s.includes("Persists") ||
      s.includes("Hardening") || s.includes("SelectionWithout")) {
    return "badge-crimson";
  }
  if (s === "ForecastMissing" || s === "Unreviewed" || s.includes("SingleDisclosure") || s === "SymbolicReserveInterval") {
    return "badge-violet";
  }
  if (s === "Undetermined" || s === "Tied" || s === "MortalMarginPreserved" || s.includes("LocalAgent") ||
      s.includes("CommissionedAgent") || s.includes("Voluntary") ||
      s.includes("Endless") || s.includes("NoStrict") || s.includes("Brute")) {
    return "badge-amber";
  }
  return "badge-teal";
}

function axiomBadgeClass(profile) {
  if (profile === "pure") return "badge-teal";
  if (profile === "propext/Quot") return "badge-amber";
  return "badge-gold";
}

function copyText(text, btnEl) {
  const done = () => {
    if (!btnEl) return;
    const orig = btnEl.textContent;
    btnEl.textContent = "Copied!";
    setTimeout(() => { btnEl.textContent = orig; }, 1300);
  };
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(text).then(done).catch(() => fallbackCopy(text, done));
  } else {
    fallbackCopy(text, done);
  }
}

function fallbackCopy(text, cb) {
  const ta = document.createElement("textarea");
  ta.value = text;
  ta.style.position = "fixed";
  ta.style.opacity = "0";
  document.body.appendChild(ta);
  ta.select();
  try { document.execCommand("copy"); } catch (_) {}
  document.body.removeChild(ta);
  cb();
}

// ============================================================================
// 6. INDEXING LOADED KERNEL DATA
// ============================================================================

const bridgeModes = new Map([
  ["forward", "Scripture -> Mathematical Law in Reality"],
  ["reverse", "Mathematical Law -> Clarifying Contested Scriptures"],
  ["convergence", "Full Cross-Stack Convergence"]
]);

const traditionVerdicts = new Map([
  ["proved_core", {label: "Proved Core", tone: "teal"}],
  ["mixed_with_formal_obstruction", {label: "Mixed / Formal Obstruction", filter: "Mixed / Obstruction", metric: "Mixed / Obstructed", tone: "amber"}],
  ["honest_open_hinge", {label: "Honest Open Hinge", metric: "Open Hinge", tone: "violet"}],
  ["formally_refuted", {label: "Formally Refuted", tone: "crimson"}]
]);

function indexKernelData(data) {
  state.data = data;
  state.sourceMap = new Map();
  state.readingMap = new Map();
  state.conclusionMap = new Map();
  state.downstreamMap = new Map();
  state.sourceToConclusions = new Map();
  state.sourceToReadings = new Map();
  state.engineMatches = new Map();
  state.traditionsWitnessMap = new Map(Object.entries(data.christianTraditionsHistoricalMatrix?.witnesses || {}));
  state.bridgeWitnessMap = new Map(Object.entries(data.tenEnginesBridgeWitnesses || {}));
  state.dossierMap = new Map((data.philology || []).map(d => [d.dossierId, d]));
  state.bridgeByEngineId = new Map();
  state.bridgeSources = new Map();
  state.conclusionsByDeclaration = new Map();
  for (const row of data.tenEnginesBidirectionalBridge || []) {
    if (!/^E(?:[1-9]|10)$/.test(row.engineId)) continue;
    // A duplicate identifier cannot resolve to a unique checked bridge.
    state.bridgeByEngineId.set(row.engineId, state.bridgeByEngineId.has(row.engineId) ? null : row);
  }
  for (const row of state.bridgeByEngineId.values()) {
    if (!row) continue;
    const passages = row.reverse?.passageIds;
    const studies = row.forward?.studies;
    const ids = [row.forward?.sourceId, ...(Array.isArray(passages) ? passages : []),
      ...(Array.isArray(studies) ? studies.map(s => s.sourceId) : [])];
    for (const id of new Set(ids.filter(Boolean))) {
      if (!state.bridgeSources.has(id)) state.bridgeSources.set(id, []);
      state.bridgeSources.get(id).push(row.engineId);
    }
  }
  state.transferKindFilter = "all";
  state.traditionEra = "all";
  state.traditionVerdict = "all";
  state.traditionQuery = "";
  state.traditionId = null;
  state.bridgeEngine = "E1";
  state.bridgeMode = "forward";
  state.selectedConclusionId = null;
  state.inspectorHistory = [];

  for (const s of data.sources || []) {
    state.sourceMap.set(s.id, s);
  }
  for (const r of data.readings || []) {
    state.readingMap.set(r.readingId, r);
    if (!state.sourceToReadings.has(r.sourceId)) state.sourceToReadings.set(r.sourceId, []);
    state.sourceToReadings.get(r.sourceId).push(r);
  }
  for (const c of data.conclusions || []) {
    state.conclusionMap.set(c.id, c);
    if (c.leanDeclaration) state.conclusionsByDeclaration.set(c.leanDeclaration, c);
    state.downstreamMap.set(c.id, []);
    for (const b of c.sourceBindings || []) {
      if (!state.sourceToConclusions.has(b.sourceId)) state.sourceToConclusions.set(b.sourceId, []);
      const arr = state.sourceToConclusions.get(b.sourceId);
      if (!arr.includes(c.id)) arr.push(c.id);
    }
  }
  // Build reverse DAG adjacency
  for (const c of data.conclusions || []) {
    const vSet = new Set(c.verifiedLeanProofDeps || []);
    const cSet = new Set(c.conceptualDependsOn || []);
    const allUp = new Set([...vSet, ...cSet]);
    for (const upId of allUp) {
      if (!state.downstreamMap.has(upId)) state.downstreamMap.set(upId, []);
      state.downstreamMap.get(upId).push({
        id: c.id,
        verified: vSet.has(upId),
        conceptual: cSet.has(upId)
      });
    }
  }

  // Match conclusions dynamically to the 6 Irreducible Super-Engines
  for (const eng of SIX_SUPER_ENGINES) {
    const modSet = new Set(eng.matchModules);
    const matchedIds = [];
    for (const c of data.conclusions || []) {
      const tail = (c.moduleName || "").split(".").pop();
      const hay = `${c.title || ""} ${c.formalStatement || ""} ${c.moduleName || ""}`.toLowerCase();
      if (modSet.has(tail) || eng.matchKeywords.some((kw) => hay.includes(kw))) {
        matchedIds.push(c.id);
      }
    }
    state.engineMatches.set(eng.id, matchedIds);
  }

  // Precompute baseline verdicts for live diffing
  state.baselineVerdicts = evaluateProfileExact(makeBaselineProfile(), state.sourceMap);

  // Default selected conclusion: high-connectivity theorem K.ONT.001 or first entry
  if (!state.selectedConclusionId && (data.conclusions || []).length > 0) {
    state.selectedConclusionId = state.conclusionMap.has("K.WVA.006")
      ? "K.WVA.006"
      : data.conclusions[0].id;
  }
}

// ============================================================================
// 7. PARETO DOMINANCE ENGINE (for Tab 2 32-cell sweep and Tab 4 Arena)
// ============================================================================


// ============================================================================
// 8. RENDERING: HEADER TELEMETRY & NAVIGATION
// ============================================================================

function renderHeaderTelemetry() {
  const badgeEng = document.getElementById("badgeEngines");
  if (badgeEng) badgeEng.textContent = String(SIX_SUPER_ENGINES.length);
  document.getElementById("badgeTraditions").textContent = state.data.christianTraditionsHistoricalMatrix?.entries?.length ?? 0;
  document.getElementById("badgeBridge").textContent = state.bridgeByEngineId.size;
  const st = state.data?.stats;
  const el = document.getElementById("kernelTelemetry");
  if (!st || !el) return;
  const transfersCount = state.data?.oneRealityArchitecture?.constraintTransfers?.length || 0;
  el.innerHTML = `
    <span class="tele-pill tele-gold">Lean ${esc(st.leanVersion || "4.36.0")}</span>
    <span class="tele-pill">${SIX_SUPER_ENGINES.length} Super-Engines</span>
    <span class="tele-pill">${formatNum(st.totalConclusions)} Conclusions</span>
    ${transfersCount ? `<span class="tele-pill">${formatNum(transfersCount)} Transfers</span>` : ""}
    <span class="tele-pill">${formatNum(st.deepSources)} Tier-1 Sources</span>
    <span class="tele-pill">${formatNum(st.philologyDossiers)} Philology Dossiers</span>
    <span class="tele-pill tele-teal">No proof placeholders or custom axioms</span>
  `;
  const badge = document.getElementById("badgeConclusions");
  if (badge) badge.textContent = String(st.totalConclusions || state.data.conclusions.length);
  const subSrc = document.getElementById("subCountSources");
  if (subSrc) subSrc.textContent = formatNum(state.data.sources?.length || st.deepSources);
  const subPhil = document.getElementById("subCountPhilology");
  if (subPhil) subPhil.textContent = formatNum(state.data.philology?.length || st.philologyDossiers);
}

function routeHash(...parts) {
  return "#" + parts.map(part => encodeURIComponent(part)).join("/");
}

function navigate(...parts) {
  const hash = routeHash(...parts);
  if (location.hash !== hash) history.pushState(null, "", hash);
  handleHashNavigation();
}

function setActiveTab(tab, updateHash = true) {
  if (tab === "arena") tab = "observatory";
  const valid = ["engines", "simulator", "conclusions", "observatory", "sources", "traditions", "bridge"];
  if (!valid.includes(tab)) tab = "engines";
  if (updateHash) {
    if (tab === "bridge") return navigate(tab, state.bridgeEngine || "E1", state.bridgeMode || "forward");
    return navigate(tab);
  }
  state.activeTab = tab;
  document.querySelectorAll(".tab-btn").forEach(btn => {
    const active = btn.dataset.tab === tab;
    btn.classList.toggle("active", active);
    btn.setAttribute("aria-selected", String(active));
    btn.tabIndex = active ? 0 : -1;
  });
  document.querySelectorAll(".tab-panel").forEach(panel => {
    panel.classList.toggle("active", panel.id === `panel-${tab}`);
  });
  if (!state.data) return;
  const render = {
    engines: renderEnginesTab, simulator: renderSimulatorTab, conclusions: renderConclusionsTab,
    observatory: renderObservatoryTab, sources: renderSourcesTab, traditions: renderTraditionsTab, bridge: renderBridgeTab
  };
  render[tab]();
}

function resetSourceFilters(sourceId) {
  state.sourcesSubview = "tier1";
  state.srcSearch = sourceId;
  state.srcKind = "all";
  state.srcBoundOnly = false;
  state.srcPage = 1;
  document.getElementById("srcSearchInput").value = sourceId;
  document.getElementById("srcBoundOnlyToggle").checked = false;
  document.querySelectorAll("#srcKindFilters .chip").forEach(b => b.classList.toggle("active", b.dataset.kind === "all"));
}

function handleHashNavigation() {
  const [tab = "engines", id, mode] = (location.hash.slice(1) || "engines").split("/").map(s => {
    try { return decodeURIComponent(s); } catch { return s; }
  });
  closeInspectorModal();
  closeSourceDrawer();
  if (tab === "bridge") {
    state.bridgeEngine = id || "E1";
    state.bridgeMode = bridgeModes.has(mode) ? mode : "forward";
    const canonical = routeHash(tab, state.bridgeEngine, state.bridgeMode);
    if (location.hash !== canonical) history.replaceState(null, "", canonical);
  }
  if (tab === "arena") { history.replaceState(null, "", "#observatory"); return setActiveTab("observatory", false); }
  if (tab === "traditions") {
    state.traditionId = id || null;
    const target = state.data?.christianTraditionsHistoricalMatrix?.entries?.find(e => e.id === id);
    if (target && !traditionMatches(target)) {
      state.traditionEra = state.traditionVerdict = "all";
      state.traditionQuery = "";
    }
  }
  if (tab === "engines" && id && SIX_SUPER_ENGINES.some(e => e.id === id)) {
    state.selectedEngineId = id;
  }
  if (tab === "conclusions" && id) state.selectedConclusionId = id;
  if (tab === "sources" && id) {
    if (["tier1", "philology", "extraction"].includes(id)) {
      state.sourcesSubview = id;
      if (id === "philology" && mode) {
        state.philSearch = mode;
        state.philLang = state.philVerdict = "all";
        document.getElementById("philSearchInput").value = mode;
        document.getElementById("philLangFilter").value = "all";
        document.getElementById("philVerdictFilter").value = "all";
      }
    } else {
      resetSourceFilters(id);
    }
  }
  setActiveTab(tab, false);
  if (state.data && tab === "conclusions" && id && window.innerWidth <= 1120) openInspectorModal();
  if (state.data && tab === "traditions" && id) {
    document.getElementById(`tradition-${id}`)?.scrollIntoView({ block: "start" });
  }
}

// ============================================================================
// 9. TAB 1: THE 6 IRREDUCIBLE SUPER-ENGINES
// ============================================================================

function renderEnginesTab() {
  const st = state.data.stats;
  const transfersCount = state.data?.oneRealityArchitecture?.constraintTransfers?.length || 0;
  const heroMetrics = document.getElementById("enginesHeroMetrics");
  if (heroMetrics) {
    heroMetrics.innerHTML = `
      <div class="metric-box"><span class="metric-val">6</span><span class="metric-lbl">Irreducible Super-Engines</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(st.totalConclusions)}</span><span class="metric-lbl">Lean Conclusions</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(transfersCount)}</span><span class="metric-lbl">Cross-Layer Transfers</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(st.verifiedLeanProofEdges)}</span><span class="metric-lbl">Verified DAG Edges</span></div>
    `;
  }

  const noteEl = document.getElementById("sixEngineCompressionNote");
  if (noteEl) {
    noteEl.innerHTML = `
      <h3>Six Irreducible Engines: Joint Satisfaction &amp; Operational Independence</h3>
      <p>On a single shared operational carrier, all six Super-Engines (<code>SE1..SE6</code>) are jointly satisfiable with optimal Bayes risk <code>1/4</code>, realize all <code>2^6 = 64</code> truth masks constructively, and satisfy exact six-way leave-one-out independence (alongside the same-relation <code>SE5 &lt;-&gt; SE3</code> equivalence obstruction on one finite relation <code>R</code>). Together they power the 10-rung carrier-parametric attribute ladder, the Four Pillars, all five Open Hinges, and the 10 Scripture &lt;-&gt; Reality domain bridges in Tab VII.</p>
      <div class="chip-group" style="margin-top:0.45rem;">
        <button type="button" class="btn btn-gold btn-xs" data-conclusion-id="K.SUF.018">K.SUF.018: 6-Engine Independence &amp; 8-Account Theodicy Arena</button>
        <button type="button" class="btn btn-ghost btn-xs" data-conclusion-id="K.ONT.038">K.ONT.038: 6-Engine Grand Unification</button>
        <button type="button" class="btn btn-ghost btn-xs" data-conclusion-id="K.ONT.041">K.ONT.041: Carrier-Parametric GeneralCosmos Forcing</button>
        <button type="button" class="btn btn-ghost btn-xs" data-conclusion-id="K.ONT.033">K.ONT.033: Four Pillars Coupling</button>
      </div>
    `;
  }

  const wrap = document.getElementById("engineInterlockWrap");
  if (wrap) {
    wrap.classList.toggle("hidden", !state.showEngineInterlock);
    if (state.showEngineInterlock) renderEngineInterlockSvg();
  }

  const filtered = state.engineCluster === "all"
    ? SIX_SUPER_ENGINES
    : SIX_SUPER_ENGINES.filter((e) => e.cluster === state.engineCluster);

  const grid = document.getElementById("enginesGrid");
  grid.innerHTML = filtered.map((eng) => {
    const matched = state.engineMatches.get(eng.id) || [];
    const isSel = state.selectedEngineId === eng.id;
    return `
      <article class="engine-card ${isSel ? "selected" : ""}" data-engine-id="${eng.id}" tabindex="0" role="button" aria-expanded="${isSel}">
        <div class="engine-card-top">
          <span class="engine-num-pill">Super-Engine ${eng.number} (${eng.id})</span>
          <div style="display:flex;gap:0.35rem;flex-wrap:wrap;">
            <span class="badge">${esc(eng.clusterLabel)}</span>
            <span class="badge badge-teal badge-mono">Bridges: ${esc(eng.bridgeIds.join(", "))}</span>
            <span class="badge badge-gold badge-mono">${matched.length} conclusions</span>
          </div>
        </div>
        <h3 class="engine-title">${esc(eng.name)}</h3>
        <p class="engine-subtitle">${esc(eng.subtitle)} | ${esc(eng.lineage)}</p>
        <div class="engine-formula">${esc(eng.coreFormula)}</div>
        <p class="engine-plain">${esc(eng.plainIdea)}</p>
        <p class="engine-cure"><strong>Irreducible primitive:</strong> ${esc(eng.irreduciblePrimitive)}</p>
        <p class="engine-cure"><strong>Universal escape:</strong> ${esc(eng.cure)}</p>
        <div class="engine-domains">
          ${eng.domains.map((d) => `<span class="domain-tag">${esc(d.domain)}</span>`).join("")}
        </div>
      </article>
    `;
  }).join("");

  grid.querySelectorAll(".engine-card").forEach((card) => {
    const open = () => {
      const id = card.dataset.engineId;
      state.selectedEngineId = state.selectedEngineId === id ? null : id;
      renderEnginesTab();
      if (state.selectedEngineId) {
        document.getElementById("engineDetailDrawer")?.scrollIntoView({ behavior: "smooth", block: "nearest" });
      }
    };
    card.addEventListener("click", open);
    card.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        open();
      }
    });
  });

  renderEngineDetailDrawer();
}

function renderEngineDetailDrawer() {
  const drawer = document.getElementById("engineDetailDrawer");
  if (!drawer) return;
  const eng = SIX_SUPER_ENGINES.find((e) => e.id === state.selectedEngineId);
  if (!eng) {
    drawer.classList.add("hidden");
    drawer.innerHTML = "";
    return;
  }
  const matchedIds = state.engineMatches.get(eng.id) || [];
  const matchedConcs = matchedIds.map((id) => state.conclusionMap.get(id)).filter(Boolean);
  const flagshipConcs = (eng.flagshipConclusions || []).map((id) => state.conclusionMap.get(id)).filter(Boolean);

  drawer.classList.remove("hidden");
  drawer.innerHTML = `
    <div class="card-header compact">
      <div>
        <span class="kicker">Super-Engine ${eng.number} (${eng.id}) Deep Dive | <code>${esc(eng.leanCtor)}</code></span>
        <h3>${esc(eng.name)}: ${esc(eng.subtitle)}</h3>
        <p class="card-sub">Classical Lineage: ${esc(eng.lineage)}</p>
        <p class="card-sub" style="margin-top:0.2rem;"><strong>Scripture &lt;-&gt; Reality Bridges:</strong> ${esc(eng.bridgeSummary)}</p>
      </div>
      <div style="display:flex;gap:0.45rem;flex-wrap:wrap;align-items:flex-start;">
        <button type="button" class="btn btn-gold btn-sm" id="jumpEngineToConclusionsBtn">
          Filter all ${matchedConcs.length} conclusions in Proof-DAG Explorer -&gt;
        </button>
        ${eng.bridgeIds.map((eid) => `<button type="button" class="btn btn-ghost btn-sm" data-bridge-engine="${esc(eid)}">Bridge ${esc(eid)} -&gt;</button>`).join("")}
        <button type="button" class="btn btn-ghost btn-sm" id="closeEngineDetailBtn">Close</button>
      </div>
    </div>

    <div class="engine-formula">${esc(eng.coreFormula)}</div>
    <div class="engine-eq-list">
      <div class="muted-note" style="font-size:0.82rem;"><strong>Why irreducible (cannot collapse into the other 5):</strong> ${esc(eng.irreduciblePrimitive)}</div>
      ${eng.extraFormulas.map((f) => `<div class="muted-note" style="font-family:var(--font-mono);font-size:0.8rem;">${esc(f)}</div>`).join("")}
    </div>

    ${flagshipConcs.length ? `
    <div style="margin:0.6rem 0 0.85rem;">
      <div style="font-size:0.74rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);font-weight:700;margin-bottom:0.35rem;">Flagship v1 Capstone Conclusions</div>
      <div class="chip-group">
        ${flagshipConcs.map((c) => `<button type="button" class="btn btn-gold btn-xs" data-jump-conc="${esc(c.id)}">${esc(c.id)}: ${esc(c.title.slice(0, 56))}${c.title.length > 56 ? "..." : ""}</button>`).join("")}
      </div>
    </div>` : ""}

    <div class="engine-detail-grid">
      <div>
        <h4 style="margin:0 0 0.5rem;font-size:0.8rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Governed Domains &amp; Lean Modules</h4>
        <table class="engine-domain-table">
          <thead>
            <tr><th>Domain</th><th>Structural Instantiation</th><th>Lean Module</th></tr>
          </thead>
          <tbody>
            ${eng.domains.map((d) => {
              const relPath = moduleToPath(d.module);
              return `
                <tr>
                  <td><strong>${esc(d.domain)}</strong></td>
                  <td>${esc(d.summary)}</td>
                  <td>
                    <a href="${REPO_GITHUB_BLOB}${esc(relPath)}" target="_blank" rel="noopener noreferrer" style="font-family:var(--font-mono);font-size:0.74rem;">
                      ${esc(d.module.split(".").pop())}.lean
                    </a>
                  </td>
                </tr>
              `;
            }).join("")}
          </tbody>
        </table>
      </div>

      <div>
        <h4 style="margin:0 0 0.5rem;font-size:0.8rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Explore related conclusions (${matchedConcs.length})</h4>
        <div class="engine-sample-concs">
          ${matchedConcs.slice(0, 14).map((c) => `
            <button type="button" class="mini-conc-btn" data-jump-conc="${esc(c.id)}">
              <div class="mini-conc-head">
                <span>${esc(c.id)}</span>
                <span class="badge ${axiomBadgeClass(c.axiomProfile)}">${esc(c.axiomProfile)}</span>
              </div>
              <div class="mini-conc-title">${esc(c.title)}</div>
            </button>
          `).join("")}
        </div>
      </div>
    </div>
  `;

  drawer.querySelector("#closeEngineDetailBtn")?.addEventListener("click", () => {
    state.selectedEngineId = null;
    renderEnginesTab();
  });
  drawer.querySelector("#jumpEngineToConclusionsBtn")?.addEventListener("click", () => {
    state.concEngine = eng.id;
    state.concPage = 1;
    const sel = document.getElementById("concEngineFilter");
    if (sel) sel.value = eng.id;
    setActiveTab("conclusions");
  });
  drawer.querySelectorAll("[data-jump-conc]").forEach((btn) => {
    btn.addEventListener("click", () => {
      openConclusionInTab(btn.dataset.jumpConc);
    });
  });
}

function renderEngineInterlockSvg() {
  const container = document.getElementById("engineInterlockSvg");
  if (!container) return;
  const nodes = [
    { id: "SE1", x: 156, y: 78, label: "SE1. Fiber-Galois Blindness", sub: "Quotients, Interiors & BFT", color: "var(--gold)" },
    { id: "SE4", x: 470, y: 78, label: "SE4. Variational & MDL", sub: "Gibbs/KL, Price & Goodhart", color: "var(--gold)" },
    { id: "SE5", x: 784, y: 78, label: "SE5. Modal GL Aseity", sub: "Well-Founded Lob & Unity", color: "var(--violet)" },

    { id: "SE2", x: 156, y: 230, label: "SE2. Switched Affine Viability", sub: "Contractions & Trap Basins", color: "var(--teal)" },
    { id: "SE3", x: 470, y: 230, label: "SE3. Network Hodge & Hall", sub: "DEC, Bearer Floors & 2-Clock", color: "var(--teal)" },
    { id: "SE6", x: 784, y: 230, label: "SE6. Spectral & Stopping", sub: "Braess, CHSH 15/16 & Phase II", color: "var(--amber)" }
  ];
  const nodeMap = new Map(nodes.map((n) => [n.id, n]));
  const edges = [
    ["SE1", "SE4", "Fiber collapse -> Bayes risk 1/4 to 1/2"],
    ["SE5", "SE1", "GL blind-stage curtain"],
    ["SE5", "SE3", "Same-relation H^1 = 0 <-> GL Lob"],
    ["SE3", "SE5", "Acyclic vs cyclic Sardex clearing"],
    ["SE4", "SE3", "Variational pricing & bearer floors"],
    ["SE2", "SE6", "Rescue latency vs stopping deadline"],
    ["SE6", "SE2", "Reserve cap & harmonic horizon"],
    ["SE1", "SE2", "Two-sided [L, U] & anti-bypassing"],
    ["SE4", "SE6", "5-Hinge MDL & common-shock capture"]
  ];

  const edgeSvg = edges.map(([fromId, toId]) => {
    const a = nodeMap.get(fromId);
    const b = nodeMap.get(toId);
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const cx = (a.x + b.x) / 2 + (dy === 0 ? 0 : dy > 0 ? 22 : -22);
    const cy = (a.y + b.y) / 2 + (dx === 0 ? 0 : dx > 0 ? -20 : 20);
    return `<path d="M ${a.x} ${a.y} Q ${cx} ${cy} ${b.x} ${b.y}" fill="none" stroke="var(--border-strong)" stroke-width="1.6" marker-end="url(#engArrow)" opacity="0.85"/>`;
  }).join("");

  const nodeSvg = nodes.map((n) => {
    const sel = state.selectedEngineId === n.id;
    const cnt = (state.engineMatches.get(n.id) || []).length;
    return `
      <g class="dag-node" data-svg-eng="${n.id}" transform="translate(${n.x - 130}, ${n.y - 29})">
        <rect width="260" height="58" rx="8" fill="${sel ? "var(--gold-soft)" : "var(--bg-card)"}" stroke="${sel ? "var(--gold)" : n.color}" stroke-width="${sel ? 2.4 : 1.5}"/>
        <text x="12" y="23" fill="var(--text)" font-size="11.5" font-weight="700" font-family="var(--font-sans)">${esc(n.label)}</text>
        <text x="12" y="42" fill="var(--text-muted)" font-size="9.5" font-family="var(--font-mono)">${esc(n.sub)} (${cnt})</text>
      </g>
    `;
  }).join("");

  container.innerHTML = `
    <svg viewBox="0 0 940 308" width="100%" style="min-width:740px;max-height:320px;display:block;">
      <defs>
        <marker id="engArrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--gold)"/>
        </marker>
      </defs>
      ${edgeSvg}
      ${nodeSvg}
    </svg>
  `;

  container.querySelectorAll("[data-svg-eng]").forEach((g) => {
    g.addEventListener("click", () => {
      state.selectedEngineId = g.dataset.svgEng;
      renderEnginesTab();
    });
  });
}

// ============================================================================
// 10. TAB 2: LIVE 5-HINGE & READING SIMULATOR
// ============================================================================

function renderSimulatorTab() {
  renderProfilePresets();
  renderSimControls();
  renderSimVerdicts();
  renderHinge3FourSayingCard();
  renderSensitivityTable();
}

function renderProfilePresets() {
  const wrap = document.getElementById("profilePresetButtons");
  const meta = document.getElementById("activeProfileMeta");
  const readingsWrap = document.getElementById("activeProfileReadingsWrap");
  const readingsSummary = document.getElementById("activeProfileReadingsSummary");
  const readingsList = document.getElementById("activeProfileReadingsList");
  if (!wrap) return;

  const profiles = state.data.profiles || [];
  const buttons = [
    ...profiles.map((p) => ({ id: p.profileId, label: STANDARD_PROFILE_PARAMS[p.profileId]?.().profileLabel ?? p.profileLabel })),
    { id: "neutralCalibrationBase", label: "Neutral Calibration Base (Zero-Smuggling)" }
  ];

  wrap.innerHTML = buttons.map((b) => `
    <button type="button" class="preset-btn ${state.activePresetId === b.id ? "active" : ""}" data-preset-id="${esc(b.id)}">
      ${esc(b.label)}
    </button>
  `).join("");

  wrap.querySelectorAll(".preset-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      const pid = btn.dataset.presetId;
      const factory = STANDARD_PROFILE_PARAMS[pid] || makeBaselineProfile;
      state.simProfile = factory();
      state.activePresetId = pid;
      renderSimulatorTab();
    });
  });

  const compiled = profiles.find((p) => p.profileId === state.activePresetId);
  if (compiled) {
    meta.innerHTML = `
      <span class="badge ${compiled.isPhilologicallyAdmissible ? "badge-teal" : "badge-crimson"}">
        Philology Gate: ${compiled.isPhilologicallyAdmissible ? "Admissible" : "Rejected"}
      </span>
      <span class="badge ${compiled.isReadingConsistent ? "badge-teal" : "badge-crimson"}">
        Reading Consistency: ${compiled.isReadingConsistent ? "Consistent" : "Conflict"}
      </span>
      <span class="badge badge-gold badge-mono">${(compiled.activeReadings || []).length} readings</span>
    `;
    readingsWrap.classList.remove("hidden");
    readingsSummary.textContent = `Inspect ${(compiled.activeReadings || []).length} active primary-source & premise readings in ${compiled.profileId}`;
    readingsList.innerHTML = (compiled.activeReadings || []).map((rid) => {
      const rd = state.readingMap.get(rid);
      return `<span class="badge badge-mono" title="${esc(rd?.label || rid)}">${esc(rid)}</span>`;
    }).join("");
  } else if (state.activePresetId === "neutralCalibrationBase") {
    meta.innerHTML = `<span class="badge badge-gold">0 readings | Certified Neutral Skeleton</span>`;
    readingsWrap.classList.add("hidden");
  } else {
    meta.innerHTML = `<span class="badge badge-amber">Custom Interactive Perturbation</span>`;
    readingsWrap.classList.add("hidden");
  }
}

function renderSimControls() {
  const col = document.getElementById("simControlsCol");
  if (!col) return;
  const p = state.simProfile;

  // Quick preview math for Hinge 2 & Hinge 3
  const h2Cost = Rat.tryParse(p.hinge2ObservedCostRatio);
  const h2Res = Rat.tryParse(p.hinge2ResolutionFactor);
  const h2Prod = h2Cost && h2Res ? h2Cost.mul(h2Res) : null;

  const h3C = Rat.tryParse(p.hinge3CosmoBF);
  const h3M = Rat.tryParse(p.hinge3MiracleBF);
  const h3P = Rat.tryParse(p.hinge3PrerogativeBF);
  const h3Odds = h3C && h3M && h3P && h3C.gt(RAT_ZERO) && h3M.gt(RAT_ZERO) && h3P.gt(RAT_ZERO)
    ? h3C.mul(h3M).mul(h3P).mul(Rat.twoPow(-(Math.trunc(Number(p.hinge3ExtraBits) || 0))))
    : null;

  col.innerHTML = `
    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>Hinge 1: Personal Fidelity vs. Axiarchy</span><span class="badge badge-mono">Owner Mode</span></h4>
      <div class="field-row">
        <label for="sim_h1">Pledge Owner / Cross-Death Restorer</label>
        <select id="sim_h1" class="input-select" data-field="hinge1Owner">
          <option value="personalSource" ${p.hinge1Owner === "personalSource" ? "selected" : ""}>personalSource (Personal Creator owns pledge)</option>
          <option value="localImpersonalAgent" ${p.hinge1Owner === "localImpersonalAgent" ? "selected" : ""}>localImpersonalAgent (Local restorer keeps pledge)</option>
          <option value="noCrossDeathRestorer" ${p.hinge1Owner === "noCrossDeathRestorer" ? "selected" : ""}>noCrossDeathRestorer (Agentless selector)</option>
          <option value="undetermined" ${p.hinge1Owner === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
        </select>
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What this input means:</strong> Who actually owns and delivers cross-death restoration? In the Inverse Divinity Solver, Personal Logos overtakes an impersonal order iff Hinge 1 supplies a distinguishing factor above 16/5.</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>Hinge 2: Evidential Horror &amp; Hiddenness</span><span class="badge badge-mono">Mortal Marginal</span></h4>
      <div class="field-row">
        <label for="sim_h2mode">Evaluation Mode</label>
        <select id="sim_h2mode" class="input-select" data-field="hinge2Mode">
          <option value="mortalMarginal" ${p.hinge2Mode === "mortalMarginal" ? "selected" : ""}>mortalMarginal (Default: unobserved post-mortem repair preserves mortal ratio)</option>
          <option value="adverseMortal" ${p.hinge2Mode === "adverseMortal" ? "selected" : ""}>adverseMortal (Declared adverse mortal ratio &lt; 1 persists)</option>
          <option value="observedResolutionQuery" ${p.hinge2Mode === "observedResolutionQuery" ? "selected" : ""}>observedResolutionQuery (Observed in-life resolution query only)</option>
          <option value="undetermined" ${p.hinge2Mode === "undetermined" ? "selected" : ""}>undetermined</option>
        </select>
      </div>
      <div class="field-inline-3">
        <div class="field-row">
          <label for="sim_h2cost">Mortal Cost Ratio</label>
          <input id="sim_h2cost" class="input-text input-mono" value="${esc(p.hinge2ObservedCostRatio)}" data-field="hinge2ObservedCostRatio">
          <div class="quick-val-row">
            ${["1/10", "1/3", "1/2", "1"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge2ObservedCostRatio" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
        <div class="field-row">
          <label for="sim_h2res">Observed Res. BF</label>
          <input id="sim_h2res" class="input-text input-mono" value="${esc(p.hinge2ResolutionFactor)}" data-field="hinge2ResolutionFactor">
          <div class="quick-val-row">
            ${["1/2", "1", "3"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge2ResolutionFactor" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
        <div class="field-row">
          <label for="sim_h2sight">Sighting Ratio</label>
          <input id="sim_h2sight" class="input-text input-mono" value="${esc(p.hinge2SightingRatio)}" data-field="hinge2SightingRatio">
          <div class="quick-val-row">
            ${["1/2", "1", "2"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge2SightingRatio" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
      </div>
      <div class="live-formula-chip">
        ${p.hinge2Mode === "observedResolutionQuery"
          ? `Observed-Query Product = ${h2Prod ? `${h2Prod.format()} (approx ${h2Prod.toApprox(4)}) vs break-even 1` : "invalid rational"}`
          : `Mortal Ratio = ${h2Cost ? (h2Cost.eq(RAT_ONE) && p.hinge2Mode === "mortalMarginal" ? "ForecastMissing (1 = no frozen mortal forecast)" : `${h2Cost.format()} (preserved unchanged by unobserved post-mortem repair)`) : "invalid rational"}`}
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What these inputs mean:</strong> <em>Mortal Cost Ratio</em> compares expected mortal suffering under theism vs. its rival (1 in default mode triggers <code>ForecastMissing</code> because no frozen mortal forecast exists). <em>Observed Res. BF</em> applies only to in-life resolution queries. <em>Sighting Ratio</em> (&gt; 1) tests whether failing to see a purpose is genuinely diagnostic.</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>Hinge 3: Creator vs. Commissioned Agent</span><span class="badge badge-mono">Exact Odds</span></h4>
      <div class="field-inline-3">
        <div class="field-row">
          <label for="sim_h3c">Cosmo BF</label>
          <input id="sim_h3c" class="input-text input-mono" value="${esc(p.hinge3CosmoBF)}" data-field="hinge3CosmoBF">
        </div>
        <div class="field-row">
          <label for="sim_h3m">Miracle BF</label>
          <input id="sim_h3m" class="input-text input-mono" value="${esc(p.hinge3MiracleBF)}" data-field="hinge3MiracleBF">
        </div>
        <div class="field-row">
          <label for="sim_h3p">Prerogative BF</label>
          <input id="sim_h3p" class="input-text input-mono" value="${esc(p.hinge3PrerogativeBF)}" data-field="hinge3PrerogativeBF">
        </div>
      </div>
      <div class="quick-val-row" style="margin-bottom:0.55rem;">
        <span style="font-size:0.7rem;color:var(--text-dim);margin-right:0.25rem;">Prerogative presets:</span>
        ${["1/13", "3/13", "6/13", "1", "13/6", "13"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge3PrerogativeBF" data-qval="${v}">${v}</button>`).join("")}
      </div>
      <div class="field-row">
        <label for="sim_h3bits">
          <span>Extra Coding Bits (d = Creator bits - Agent bits)</span>
          <strong class="badge-mono" style="color:var(--gold-strong);">${p.hinge3ExtraBits} bits (2^(${-p.hinge3ExtraBits}))</strong>
        </label>
        <input id="sim_h3bits" type="range" min="-6" max="11" step="1" value="${p.hinge3ExtraBits}" data-field="hinge3ExtraBits" style="width:100%;accent-color:var(--gold);">
      </div>
      <div class="live-formula-chip">
        Exact Posterior Odds = ${h3Odds ? `${h3Odds.format()} (approx ${h3Odds.toApprox(5)})` : "invalid factor (must be > 0)"}
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What these inputs mean:</strong> Multiplies three evidence Bayes factors (<em>Cosmo BF</em>, <em>Miracle BF</em>, and historical/textual <em>Prerogative BF</em>) by the complexity prior <code>2^(-d)</code>. Positive <code>d</code> penalizes extra Creator clauses (+3 bits for kenosis divides odds by 8); negative <code>d</code> penalizes extra Agent clauses (-3 bits for a cultic exception). Final odds &gt; 1 favor Creator; &lt; 1 favor Commissioned Agent.</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>Hinge 4: Free Refusal vs. Restorative Grace</span><span class="badge badge-mono">Finality</span></h4>
      <div class="field-inline-2">
        <div class="field-row">
          <label for="sim_h4pol">Seal Assessment Policy</label>
          <select id="sim_h4pol" class="input-select" data-field="hinge4SealPolicy">
            <option value="voluntaryOnly" ${p.hinge4SealPolicy === "voluntaryOnly" ? "selected" : ""}>voluntaryOnly (Only uncoerced voluntary choices can seal finality)</option>
            <option value="unrestrictedSeals" ${p.hinge4SealPolicy === "unrestrictedSeals" ? "selected" : ""}>unrestrictedSeals (Allows involuntary or imposed final sealing)</option>
            <option value="undetermined" ${p.hinge4SealPolicy === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_h4dyn">Resistance Dynamics (Equal-Footing Families)</label>
          <select id="sim_h4dyn" class="input-select" data-field="hinge4DynamicsType">
            <option value="singleDisclosureTwoOutcome" ${p.hinge4DynamicsType === "singleDisclosureTwoOutcome" ? "selected" : ""}>singleDisclosureTwoOutcome (Neutral 2-outcome: accept or refuse)</option>
            <option value="singleDisclosureThreeOutcome" ${p.hinge4DynamicsType === "singleDisclosureThreeOutcome" ? "selected" : ""}>singleDisclosureThreeOutcome (Neutral 3-outcome: accept, refuse, undecided)</option>
            <option value="uniformCap" ${p.hinge4DynamicsType === "uniformCap" ? "selected" : ""}>uniformCap (Illustrative: repeated stay chance capped below 1)</option>
            <option value="hardeningAfter" ${p.hinge4DynamicsType === "hardeningAfter" ? "selected" : ""}>hardeningAfter (Illustrative: locks refusal after N declines)</option>
            <option value="unboundedOscillation" ${p.hinge4DynamicsType === "unboundedOscillation" ? "selected" : ""}>unboundedOscillation (Endless deliberation stays open)</option>
            <option value="undetermined" ${p.hinge4DynamicsType === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
      </div>
      <div class="field-row" style="margin-top:0.5rem;">
        <label class="toggle-check">
          <input type="checkbox" id="sim_h4seal" ${p.hinge4PermitsSeal ? "checked" : ""} data-field="hinge4PermitsSeal">
          <span>Invitations Permit Finality Seal (<code>hinge4PermitsSeal</code>)</span>
        </label>
      </div>
      ${p.hinge4DynamicsType === "uniformCap" ? `
        <div class="field-inline-2" style="margin-top:0.5rem;">
          <div class="field-row">
            <label for="sim_h4num">Cap Numerator</label>
            <input id="sim_h4num" type="number" min="0" max="100" class="input-text input-mono" value="${p.hinge4CapNum}" data-field="hinge4CapNum">
          </div>
          <div class="field-row">
            <label for="sim_h4den">Cap Denominator</label>
            <input id="sim_h4den" type="number" min="0" class="input-text input-mono" value="${p.hinge4CapDen}" data-field="hinge4CapDen">
          </div>
        </div>
      ` : ""}
      ${p.hinge4DynamicsType === "hardeningAfter" ? `
        <div class="field-row" style="margin-top:0.5rem;">
          <label for="sim_h4hard">Hardening Threshold (declines)</label>
          <input id="sim_h4hard" type="number" min="0" max="100" class="input-text input-mono" value="${p.hinge4HardeningThreshold}" data-field="hinge4HardeningThreshold">
        </div>
      ` : ""}
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What these inputs mean:</strong> Tests how voluntary choice interacts with long-run restoration, conditional cessation, hardening, or endless deliberation. Lean proves (<code>K.HNG.044</code>) that two processes can agree identically on every finite step and still reach opposite infinite-horizon fates, so no finite mortal record can settle Hinge 4.</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>Hinge 5: Pre-Human Animal Pain &amp; Reserve</span><span class="badge badge-mono">Symbolic Interval</span></h4>
      <div class="field-row">
        <label for="sim_h5mode">Reserve Regime</label>
        <select id="sim_h5mode" class="input-select" data-field="hinge5Mode">
          <option value="selectiveDomainLawful" ${p.hinge5Mode === "selectiveDomainLawful" ? "selected" : ""}>selectiveDomainLawful (Primary: falsifiable on signs)</option>
          <option value="globalReserveBaseline" ${p.hinge5Mode === "globalReserveBaseline" ? "selected" : ""}>globalReserveBaseline (Global floor w everywhere)</option>
          <option value="selectivePreventionZero" ${p.hinge5Mode === "selectivePreventionZero" ? "selected" : ""}>selectivePreventionZero (w = 0, collapses toward 0)</option>
          <option value="undetermined" ${p.hinge5Mode === "undetermined" ? "selected" : ""}>undetermined</option>
        </select>
      </div>
      <div class="field-inline-3">
        <div class="field-row">
          <label for="sim_h5w">Reserve Weight w</label>
          <input id="sim_h5w" class="input-text input-mono" value="${esc(p.hinge5ReserveWeight)}" data-field="hinge5ReserveWeight">
          <div class="quick-val-row">
            ${["0", "1/4", "1/2", "1"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge5ReserveWeight" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
        <div class="field-row">
          <label for="sim_h5q">Prevention Cap q</label>
          <input id="sim_h5q" class="input-text input-mono" value="${esc(p.hinge5SelectiveCap)}" data-field="hinge5SelectiveCap">
          <div class="quick-val-row">
            ${["0", "1/2", "1"].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge5SelectiveCap" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
        <div class="field-row">
          <label for="sim_h5n">Episodes n</label>
          <input id="sim_h5n" type="number" min="0" max="${MAX_SIM_ANIMAL_EPISODES}" class="input-text input-mono" value="${p.hinge5AnimalEpisodes}" data-field="hinge5AnimalEpisodes">
          <div class="quick-val-row">
            ${[1, ILLUSTRATIVE_ANIMAL_EPISODES, 20].map((v) => `<button type="button" class="qval-btn" data-qfield="hinge5AnimalEpisodes" data-qval="${v}">${v}</button>`).join("")}
          </div>
        </div>
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What w, q, and n mean:</strong> <code>w</code> (0 to 1) is the prior weight on a lawful-order branch that does not selectively intervene in every natural-pain event; <code>q</code> is the per-episode probability under selective intervention; <code>n</code> is the count of independent pain episodes. If <code>w = 0</code>, likelihood decays like <code>q^n -&gt; 0</code>; if <code>w &gt; 0</code>, the Bayes factor stays inside <code>[w, w + (1-w)*q^n]</code>.</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>13th Axis: Signs &amp; Cosmology Channel</span><span class="badge badge-mono">Blank = ForecastMissing</span></h4>
      <div class="field-inline-2">
        <div class="field-row">
          <label for="sim_cosmo_f">Scoped Cosmology BF (optional)</label>
          <input id="sim_cosmo_f" class="input-text input-mono" placeholder="blank = conservative (1)" value="${esc(p.cosmoForecastBF)}" data-field="cosmoForecastBF">
        </div>
        <div class="field-row">
          <label for="sim_sign_f">Marked-Sign BF (optional)</label>
          <input id="sim_sign_f" class="input-text input-mono" placeholder="blank = ForecastMissing" value="${esc(p.signChannelBF)}" data-field="signChannelBF">
        </div>
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What these inputs mean:</strong> Verified physical laws actively constrain admissible higher-layer models even when no predictive likelihood ratio is supplied. Leave Marked-Sign LR blank to preserve the honest <code>ForecastMissing</code> guard (enter <code>0</code> for an explicit zero-support refutation).</p>
    </div>

    <div class="sim-group-card">
      <h4 class="sim-group-title"><span>7 Expanded Kernel Axes</span><span class="badge badge-mono">Institutional &amp; Ontological</span></h4>
      <div class="field-inline-2">
        <div class="field-row">
          <label for="sim_safe">Safeguarding</label>
          <select id="sim_safe" class="input-select" data-field="safeguarding">
            <option value="strengthenedSuite" ${p.safeguarding === "strengthenedSuite" ? "selected" : ""}>strengthenedSuite (12 checks + participation, restoration &amp; bounded review)</option>
            <option value="staticTwelveOnly" ${p.safeguarding === "staticTwelveOnly" ? "selected" : ""}>staticTwelveOnly (Paper checklist only; fails retaliation/review audits)</option>
            <option value="undetermined" ${p.safeguarding === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_alloc">Allocation</label>
          <select id="sim_alloc" class="input-select" data-field="allocation">
            <option value="bearerFloorPreserving" ${p.allocation === "bearerFloorPreserving" ? "selected" : ""}>bearerFloorPreserving (Protects each injured person's non-fungible floor)</option>
            <option value="aggregateSumOnly" ${p.allocation === "aggregateSumOnly" ? "selected" : ""}>aggregateSumOnly (Anonymous total welfare sum; can sacrifice a bearer)</option>
            <option value="undetermined" ${p.allocation === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_ont">Ontology Ground</label>
          <select id="sim_ont" class="input-select" data-field="ontologyGround">
            <option value="wellFoundedGround" ${p.ontologyGround === "wellFoundedGround" ? "selected" : ""}>wellFoundedGround (Contingent chains terminate in self-existent ground)</option>
            <option value="bruteOrRegress" ${p.ontologyGround === "bruteOrRegress" ? "selected" : ""}>bruteOrRegress (Unexplained brute fact or infinite regress)</option>
            <option value="undetermined" ${p.ontologyGround === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_mod">Modal Creation</label>
          <select id="sim_mod" class="input-select" data-field="modalCreation">
            <option value="creativeFreedomL0" ${p.modalCreation === "creativeFreedomL0" ? "selected" : ""}>creativeFreedomL0 (Distinct possible worlds + option not to create)</option>
            <option value="globalCollapseL4" ${p.modalCreation === "globalCollapseL4" ? "selected" : ""}>globalCollapseL4 (Necessitarian collapse: only one world possible)</option>
            <option value="undetermined" ${p.modalCreation === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_id">Personal Identity</label>
          <select id="sim_id" class="input-select" data-field="identityContinuity">
            <option value="numericalContinuity" ${p.identityContinuity === "numericalContinuity" ? "selected" : ""}>numericalContinuity (Same original bearer, no split/copy replacement)</option>
            <option value="qualitativeReplica" ${p.identityContinuity === "qualitativeReplica" ? "selected" : ""}>qualitativeReplica (Lookalike duplicate; fails original-bearer redress)</option>
            <option value="undetermined" ${p.identityContinuity === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
        <div class="field-row">
          <label for="sim_test">Testimony Dependence</label>
          <select id="sim_test" class="input-select" data-field="testimonyDependence">
            <option value="latentCopyMix" ${p.testimonyDependence === "latentCopyMix" ? "selected" : ""}>latentCopyMix (Discounts shared copying across Synoptic sources)</option>
            <option value="independentWitnesses" ${p.testimonyDependence === "independentWitnesses" ? "selected" : ""}>independentWitnesses (Assumes zero copying between witnesses)</option>
            <option value="undetermined" ${p.testimonyDependence === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
          </select>
        </div>
      </div>
      <div class="field-row" style="margin-top:0.5rem;">
        <label for="sim_ai">AI Standing</label>
        <select id="sim_ai" class="input-select" data-field="aiStanding">
          <option value="openStanding" ${p.aiStanding === "openStanding" ? "selected" : ""}>openStanding (Behavioral twins underdetermine standing)</option>
          <option value="behavioralSufficiency" ${p.aiStanding === "behavioralSufficiency" ? "selected" : ""}>behavioralSufficiency (Refuted by public twins + CMD)</option>
          <option value="undetermined" ${p.aiStanding === "undetermined" ? "selected" : ""}>undetermined (Neutral)</option>
        </select>
      </div>
      <p class="h3-toggle-hint" style="margin-top:0.35rem;"><strong>What these 7 axes test:</strong> Switching any selector above flips the matching output card immediately on the right so you can see exactly which mathematical theorem or countermodel fires when an assumption changes.</p>
    </div>
  `;

  // Bind controls
  const EXACT_BIGINT_FIELDS = new Set(["hinge4CapNum", "hinge4CapDen", "hinge4HardeningThreshold", "hinge5AnimalEpisodes"]);
  col.querySelectorAll("[data-field]").forEach((el) => {
    const evName = el.tagName === "SELECT" || el.type === "checkbox" ? "change" : "input";
    el.addEventListener(evName, () => {
      const f = el.dataset.field;
      if (el.type === "checkbox") {
        state.simProfile[f] = el.checked;
      } else if (EXACT_BIGINT_FIELDS.has(f)) {
        state.simProfile[f] = el.value;
      } else if (el.type === "number" || el.type === "range") {
        state.simProfile[f] = Number(el.value);
      } else {
        state.simProfile[f] = el.value;
      }
      state.activePresetId = "custom";
      renderProfilePresets();
      // If Hinge 4 dynamics type switched, re-render controls to show cap/threshold inputs
      if (f === "hinge4DynamicsType" || f === "hinge3ExtraBits") {
        renderSimControls();
      } else {
        // Update formula previews cleanly without losing input focus
        updateSimLiveFormulaChips();
      }
      renderSimVerdicts();
    });
  });

  col.querySelectorAll("[data-qfield]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const f = btn.dataset.qfield;
      const v = btn.dataset.qval;
      state.simProfile[f] = f === "hinge5AnimalEpisodes" ? Number(v) : v;
      state.activePresetId = "custom";
      renderProfilePresets();
      renderSimControls();
      renderSimVerdicts();
    });
  });
}

function updateSimLiveFormulaChips() {
  const p = state.simProfile;
  const chips = document.querySelectorAll("#simControlsCol .live-formula-chip");
  if (chips.length >= 2) {
    const h2Cost = Rat.tryParse(p.hinge2ObservedCostRatio);
    const h2Res = Rat.tryParse(p.hinge2ResolutionFactor);
    const h2Prod = h2Cost && h2Res ? h2Cost.mul(h2Res) : null;
    chips[0].textContent = p.hinge2Mode === "observedResolutionQuery"
      ? `Observed-Query Product = ${h2Prod ? `${h2Prod.format()} (approx ${h2Prod.toApprox(4)}) vs break-even 1` : "invalid rational"}`
      : `Mortal Ratio = ${h2Cost ? (h2Cost.eq(RAT_ONE) && p.hinge2Mode === "mortalMarginal" ? "ForecastMissing (1 = no frozen mortal forecast)" : `${h2Cost.format()} (preserved unchanged by unobserved post-mortem repair)`) : "invalid rational"}`;

    const h3C = Rat.tryParse(p.hinge3CosmoBF);
    const h3M = Rat.tryParse(p.hinge3MiracleBF);
    const h3P = Rat.tryParse(p.hinge3PrerogativeBF);
    const h3Odds = h3C && h3M && h3P && h3C.gt(RAT_ZERO) && h3M.gt(RAT_ZERO) && h3P.gt(RAT_ZERO)
      ? h3C.mul(h3M).mul(h3P).mul(Rat.twoPow(-(Math.trunc(Number(p.hinge3ExtraBits) || 0))))
      : null;
    chips[1].textContent = `Exact Posterior Odds = ${h3Odds ? `${h3Odds.format()} (approx ${h3Odds.toApprox(5)})` : "invalid factor (must be > 0)"}`;
  }
}

// Plain-English glosses for each computed Lean VerdictStatus code.
// Displayed only as UI helper text; never alters exact Lean-matched status strings.
const VERDICT_PLAIN_MEANING = {
  SourceKeepsPledge: "A personal Creator owns both the promise and cross-death restoration.",
  LocalAgentKeepsPledge: "A local finite restorer keeps the pledge without requiring a personal Creator.",
  NoCrossDeathRestorer: "No personal agent delivers cross-death redress under an impersonal selector.",
  ForecastMissing: "Honest stop: no frozen quantitative forecast is supplied, so the engine refuses to invent a Bayes factor.",
  AdverseMortalRatioPersists: "An adverse mortal likelihood ratio below 1 remains on the ledger and is not erased by unobserved post-mortem repair.",
  ObservedResolutionBalancesCost: "Only under an in-life observed resolution query does the combined product reach or exceed break-even (1).",
  CreatorFavored: "Exact rational posterior odds (after bit-length complexity penalty) exceed 1:1 for Creator identity.",
  CommissionedAgentFavored: "Exact rational posterior odds (after bit-length complexity penalty) fall below 1:1, favoring a Commissioned Agent.",
  Tied: "Posterior odds sit at exact 1:1 parity.",
  AlmostSureReconciliation: "Under a uniform sub-1 stay cap without sealing, unresolved mass vanishes in the long run.",
  VoluntaryConditionalCessationPossible: "Only an uncoerced voluntary finality seal can close a trajectory.",
  HardeningBreaksOpenFuture: "Cumulative hardening or unrestricted sealing closes off future assent after a finite threshold.",
  EndlessDeliberationPossible: "Positive population mass can remain undecided indefinitely without coerced closure.",
  SingleDisclosureTwoOutcome: "Equal-footing single-disclosure choice with two outcomes (accept or refuse) and no forced extra premise.",
  SingleDisclosureThreeOutcome: "Equal-footing single-disclosure choice with three outcomes (accept, refuse, or undecided).",
  SymbolicReserveInterval: "Exact mathematical interval [w, w + (1-w)*q^n] rather than a single fabricated point score.",
  SelectivePreventionCollapsesTowardZero: "Setting reserve weight w = 0 drives likelihood exponentially toward 0 as pain episodes grow.",
  StrengthenedSuiteSatisfied: "Passes all 12 static checks plus survivor participation, restoration, and bounded external review.",
  StaticChecksInsufficient: "Static checklists alone fail retaliation and review-capture countermodels.",
  BearerFloorPreservesRedress: "Protects every injured individual's non-fungible floor above baseline.",
  AggregateSumViolatesRedressFloor: "Maximizing anonymous total welfare can legally sacrifice an uncompensated victim.",
  CrossLayerConstraintActive: "Verified physical and mathematical laws actively constrain admissible higher-layer models.",
  ChannelSupported: "Supplied likelihood ratio exceeds 1 on this channel.",
  ChannelNeutral: "Supplied likelihood ratio equals exact 1 (neutral) on this channel.",
  ChannelAdverse: "Supplied likelihood ratio is below 1 (including 0 refutation) on this channel.",
  WellFoundedSelfExistentGround: "Well-founded dependency chains terminate in a self-existent ground.",
  BruteOrRegressUnresolved: "Leaves existence as an ungrounded brute fact or infinite regress.",
  CreativeFreedomL0: "Preserves genuine creative freedom (multiple accessible creations plus the empty option).",
  ModalCollapseL4: "Necessitarian collapse: only a single creation is modally possible.",
  NumericalBearerContinuity: "Preserves the exact same individual bearer without split or copy replacement.",
  QualitativeReplicaFailsIdentity: "A lookalike duplicate does not numerically pay redress to the original victim.",
  LatentCopyReducesJointLR: "Accounts for shared-source copying so duplicate witnesses do not masquerade as independent proof.",
  IndependentWitnessesFullWeight: "Assumes zero shared copying between witnesses (yields full multiplicative weight).",
  OpenUnderdeterminedStanding: "Outward behavior alone cannot rule out or certify inner conscious moral standing.",
  BehavioralSufficiencyRefuted: "Refuted by behavioral twins and clinical covert-awareness (CMD) evidence.",
  Undetermined: "Neutral skeleton state prior to selecting an explicit reading or premise.",
  InvalidInput: "Rejected by strict domain guard (for example, a non-positive Bayes factor or zero denominator)."
};

function renderSimVerdicts() {
  const grid = document.getElementById("simVerdictsGrid");
  const diffEl = document.getElementById("simDiffSummary");
  if (!grid) return;

  const live = evaluateProfileExact(state.simProfile, state.sourceMap);
  let flips = 0;
  let numShifts = 0;
  let unchanged = 0;

  grid.innerHTML = live.map((v, idx) => {
    const base = state.baselineVerdicts[idx];
    const statusFlipped = base && base.status !== v.status;
    const numericChanged = base && !statusFlipped && base.numericSummary !== v.numericSummary;
    if (statusFlipped) flips++;
    else if (numericChanged) numShifts++;
    else unchanged++;
    const plainMeaning = VERDICT_PLAIN_MEANING[v.status] || "";

    return `
      <div class="verdict-card ${statusFlipped ? "flipped" : numericChanged ? "numeric-shift" : ""}">
        <div class="verdict-top">
          <span class="verdict-axis">${esc(v.axis)}</span>
          <div style="display:flex;gap:0.3rem;flex-wrap:wrap;justify-content:flex-end;">
            ${v.provenanceLabel ? `<span class="badge badge-provenance">${esc(v.provenanceLabel)}</span>` : ""}
            ${statusFlipped
              ? `<span class="badge badge-crimson">STATUS FLIP vs BASELINE</span>`
              : numericChanged
                ? `<span class="badge badge-amber">NUMERIC SHIFT</span>`
                : `<span class="badge">Matches Baseline</span>`}
          </div>
        </div>
        <div class="verdict-status-line">
          <span class="badge ${statusBadgeTone(v.status)} badge-mono">${esc(v.status)}</span>
        </div>
        ${plainMeaning ? `<p class="h3-toggle-hint" style="margin:0.2rem 0 0.45rem;"><strong>Plain English:</strong> ${esc(plainMeaning)}</p>` : ""}
        ${statusFlipped ? `<div class="verdict-diff-note">Baseline: ${esc(base.status)} -&gt; Live: ${esc(v.status)}</div>` : ""}
        <div class="verdict-numeric">${esc(v.numericSummary)}</div>
        <p class="verdict-explain">${esc(v.explanation)}</p>
        <div class="verdict-witness">
          Witness: ${v.witnessTheorem ? `<code>${esc(v.witnessTheorem)}</code>` : "<span>none (domain guard, forecast missing, or undetermined)</span>"}
        </div>
      </div>
    `;
  }).join("");

  if (diffEl) {
    diffEl.innerHTML = `
      <div class="metric-box"><span class="metric-val" style="color:${flips > 0 ? "var(--crimson)" : "var(--teal)"}">${flips}</span><span class="metric-lbl">Status Flips</span></div>
      <div class="metric-box"><span class="metric-val" style="color:${numShifts > 0 ? "var(--amber)" : "var(--text-muted)"}">${numShifts}</span><span class="metric-lbl">Numeric Shifts</span></div>
      <div class="metric-box"><span class="metric-val">${unchanged} / ${live.length}</span><span class="metric-lbl">Invariant Axes</span></div>
    `;
  }
}

function renderHinge3FourSayingCard() {
  const card = document.getElementById("hinge3FourSayingCard");
  if (!card) return;
  const tbl = state.data?.hinge3FourSayingTable;
  if (!tbl || !Array.isArray(tbl.cells) || !tbl.cells.length) {
    card.classList.add("hidden");
    return;
  }
  card.classList.remove("hidden");

  const availWorship = new Set(
    tbl.cells
      .filter((c) => c.creationMode === state.h3CreationMode && c.sayingMode === state.h3SayingMode)
      .map((c) => c.worshipMode)
  );
  const effectiveWorship = availWorship.has(state.h3WorshipMode)
    ? state.h3WorshipMode
    : (availWorship.has("none") ? "none" : [...availWorship][0]);

  const activeCell = tbl.cells.find((c) =>
    c.creationMode === state.h3CreationMode &&
    c.sayingMode === state.h3SayingMode &&
    c.worshipMode === effectiveWorship
  ) || tbl.cells[0];

  const isCreator = activeCell.status === "CreatorFavored";
  const statusHuman = isCreator
    ? "Creator Identity Favored"
    : activeCell.status === "CommissionedAgentFavored"
      ? "Commissioned Agent Favored"
      : activeCell.status;

  const activeCanLoad = Boolean(activeCell && activeCell.compiledOk !== false && activeCell.prerogativeBF);
  const grossBitsNote = activeCell && activeCell.creatorGrossBits != null && activeCell.agentGrossBits != null
    ? `gross ${activeCell.creatorGrossBits} vs ${activeCell.agentGrossBits} bits, net d = ${activeCell.extraBits}`
    : `net extra bits d = ${activeCell?.extraBits ?? 0}`;
  const matt28Rows = Array.isArray(tbl.matt28SensitivityCells) ? tbl.matt28SensitivityCells : [];

  card.innerHTML = `
    <div class="card-header compact">
      <div>
        <span class="kicker">Plain-English Interactive Christology Audit (Compiled End-to-End in Lean)</span>
        <h3>Hinge 3 Contested-Saying Decision Card: Why Does This Hinge Stay Open?</h3>
        <p class="card-sub">Toggle the three real interpretive questions below to see exact posterior odds compiled directly by Lean (<code>${esc(tbl.theoremRef)}</code>), with zero hidden hand-tuning.</p>
      </div>
      <div style="display:flex;gap:0.4rem;flex-wrap:wrap;">
        <span class="badge ${tbl.antiFreeLunchBlocked ? "badge-teal" : "badge-crimson"}">
          Anti-Free-Lunch Lock: ${tbl.antiFreeLunchBlocked ? "Verified (Gross 15 vs 12 bits per clause)" : "Check"}
        </span>
        ${tbl.codeFamily ? `<span class="badge badge-mono">Code Family: ${esc(tbl.codeFamily)}</span>` : ""}
      </div>
    </div>

    <div class="h3-plain-intro">
      <p><strong>What is this testing in plain English?</strong> Both sides in Hinge 3 already agree there is a personal Creator. The debate is about the early historical texts concerning Jesus: do they fit an uncreated Creator sharing divine identity, or an exalted commissioned agent? Three core limitation passages (<strong>Mark 13:32</strong> and <strong>Matt 24:36</strong> on not knowing the hour, and <strong>John 14:28</strong> "the Father is greater than I") are held fixed across the main 1-variable comparison below, with <strong>Matt 28:18</strong> ("all authority has been given to me") reported in a separate four-saying sensitivity table.</p>
      <p><strong>Symmetric gross-vs-net MDL rule (no free lunch):</strong> Each side starts at a <strong>12-bit gross</strong> base specification. Adding a Creator kenotic/two-natures clause costs <strong>+3 gross bits</strong> (15 gross bits), and adding an Agent cultic-exception clause symmetrically costs <strong>+3 gross bits</strong> (15 gross bits). Only the <strong>net difference</strong> <code>d = Creator gross - Agent gross</code> enters posterior odds as <code>2^(-d)</code>: <code>+3</code> net bits when only Creator buys a clause, <code>0</code> net bits when neither or both buy a clause, and <code>-3</code> net bits when only Agent buys a clause. Meanwhile, adding Dead Sea Scrolls text <strong>11Q13 Melchizedek</strong> (1 of 12 ancient mediator texts transferring a YHWH verse) sets the YHWH-text transfer factor to <code>${esc(tbl.yhwhTransfer11Q13LaplaceLR)}</code> (Laplace) or <code>${esc(tbl.yhwhTransfer11Q13JeffreysLR)}</code> (Jeffreys).</p>
    </div>

    <div class="h3-toggle-grid">
      <div class="h3-toggle-box">
        <h4>1. How to read Creation texts (Col 1, John 1, Heb 1)</h4>
        <div class="chip-group">
          <button type="button" class="chip ${state.h3CreationMode === "sole_creator" ? "active" : ""}" data-h3-create="sole_creator">Sole Creator (0/12 prior)</button>
          <button type="button" class="chip ${state.h3CreationMode === "instrumental" ? "active" : ""}" data-h3-create="instrumental">Instrumental Wisdom/Logos (1/12 prior)</button>
        </div>
        <p class="h3-toggle-hint">Do the creation passages describe unshared divine creation, or a commissioned Wisdom/Logos instrument like Philo's Logos?</p>
      </div>

      <div class="h3-toggle-box">
        <h4>2. How to read the 3 Core Limitation Sayings</h4>
        <div class="chip-group">
          <button type="button" class="chip ${state.h3SayingMode === "kenotic_3bits" ? "active" : ""}" data-h3-saying="kenotic_3bits">Kenotic Self-Limitation (15 gross bits)</button>
          <button type="button" class="chip ${state.h3SayingMode === "raw_dependence_0bits" ? "active" : ""}" data-h3-saying="raw_dependence_0bits">Raw Ontological Dependence (12 gross bits)</button>
        </div>
        <p class="h3-toggle-hint">Either pay the +3 gross bit cost for voluntary incarnation limits, or score Mark 13:32, Matt 24:36, and John 14:28 directly as agent evidence at 12 gross bits.</p>
      </div>

      <div class="h3-toggle-box">
        <h4>3. Early Corporate Worship (+Rev 5, +Pliny) &amp; Symmetric Agent Clause</h4>
        <div class="chip-group">
          <button type="button" class="chip ${effectiveWorship === "none" ? "active" : ""}" data-h3-worship="none" ${!availWorship.has("none") ? "disabled" : ""}>Core 3 Creation Streams Only</button>
          <button type="button" class="chip ${effectiveWorship === "narrow_corporate_cult" ? "active" : ""}" data-h3-worship="narrow_corporate_cult" ${!availWorship.has("narrow_corporate_cult") ? "disabled title='Available on Sole+Kenotic (shipped baseline) or Instrumental+Raw Dependence'" : ""}>Narrow Cult (0/12, Hurtado/Bauckham)</button>
          <button type="button" class="chip ${effectiveWorship === "broad_veneration" ? "active" : ""}" data-h3-worship="broad_veneration" ${!availWorship.has("broad_veneration") ? "disabled title='Select Instrumental + Raw Dependence to test broad veneration'" : ""}>Broad Veneration (3/12, Segal/Boyarin)</button>
          <button type="button" class="chip ${effectiveWorship === "agent_cultic_clause" ? "active" : ""}" data-h3-worship="agent_cultic_clause" ${!availWorship.has("agent_cultic_clause") ? "disabled" : ""}>Agent Buys Cult Clause (15 gross bits)</button>
        </div>
        <p class="h3-toggle-hint">Both sides can symmetrically buy a 3-bit clause: Creator pays 15 vs. 12 gross bits (+3 net bits) for kenosis (shipped baseline ~173.23:1 with Rev 5 and Pliny), while Agent can buy a 3-bit cultic-exception clause (15 vs. 15 = 0 net bits against kenosis, or 12 vs. 15 = -3 net bits under raw dependence).</p>
      </div>
    </div>

    <div class="h3-active-banner ${isCreator ? "creator" : "agent"}">
      <div class="h3-active-headline">
        <div>
          <span class="badge ${isCreator ? "badge-teal" : "badge-amber"}">${esc(statusHuman)}</span>
          <strong style="margin-left:0.4rem;">${esc(activeCell.label)}</strong>
        </div>
        <div class="h3-odds-big">
          ${activeCanLoad ? `~${esc(activeCell.posteriorOddsDecimal)} : 1` : "Compilation Error"}
          <span style="font-size:0.78rem;font-weight:500;color:var(--text-muted);">(${esc(grossBitsNote)})</span>
        </div>
      </div>
      <p style="margin:0;font-size:0.86rem;">${esc(activeCell.plainEnglishTakeaway)}</p>
      <div class="h3-calibration-strip">
        <span class="badge badge-mono">Exact Posterior Odds: ${esc(activeCell.posteriorOdds ?? "unavailable")}</span>
        <span class="badge badge-mono">Prerogative BF: ${esc(activeCell.prerogativeBF ?? "unavailable")}</span>
        ${tbl.generativeSharedVoiceBaselineDecimal ? `<span class="badge badge-teal badge-mono">Generative Shared-Voice Baseline: ~${esc(tbl.generativeSharedVoiceBaselineDecimal)} : 1</span>` : ""}
        ${tbl.fullRangeDependenceBracket ? `<span class="badge badge-mono">Dependence Bracket (c in [0, 1]): [${esc(tbl.fullRangeDependenceBracket.minOdds)}, ${esc(tbl.fullRangeDependenceBracket.maxOdds)}] (~${esc(tbl.fullRangeDependenceBracket.minDecimal)} to ~${esc(tbl.fullRangeDependenceBracket.maxDecimal)} : 1)</span>` : ""}
        <span class="badge badge-mono">11Q13 Transfer LR: ${esc(tbl.yhwhTransfer11Q13LaplaceLR)} (Laplace) / ${esc(tbl.yhwhTransfer11Q13JeffreysLR)} (Jeffreys)</span>
        <button type="button" class="btn btn-gold btn-xs" id="loadH3CellIntoSimBtn" ${activeCanLoad ? "" : "disabled title='Cell did not compile a valid prerogative Bayes factor'"}>Load This Exact Cell Into Live Simulator</button>
      </div>
      ${tbl.calibrationNote ? `<p class="h3-toggle-hint" style="margin:0.45rem 0 0;"><strong>Dependence &amp; Pericope Scope Calibration:</strong> ${esc(tbl.calibrationNote)}${tbl.dependenceSensitivityTheoremRef ? ` (<code>${esc(tbl.dependenceSensitivityTheoremRef)}</code>)` : ""}</p>` : ""}
      ${Array.isArray(tbl.threeRateDependenceComparison) && tbl.threeRateDependenceComparison.length ? `
      <div class="table-wrap" style="margin-top:0.6rem;">
        <table class="data-table">
          <thead>
            <tr>
              <th>Registered NT Greek Overlap Rate</th>
              <th>Measured Rate</th>
              <th>Generative Shared-Voice (~)</th>
              <th>Copy-Star Upper Curve (~)</th>
              <th>Both Models Favor Creator?</th>
            </tr>
          </thead>
          <tbody>
            ${tbl.threeRateDependenceComparison.map((row) => `
              <tr class="${row.isDefault ? "h3-row-active" : ""}">
                <td><strong>${esc(row.rateLabel)}</strong>${row.isDefault ? ` <span class="badge badge-teal">Default</span>` : ""}</td>
                <td class="badge-mono">${esc(row.overlapRatePercent)} (${esc(row.overlapRate)})</td>
                <td class="badge-mono"><strong>~${esc(row.generativeSharedVoiceDecimal)} : 1</strong></td>
                <td class="badge-mono">~${esc(row.copyStarDecimal)} : 1</td>
                <td><span class="badge ${row.creatorFavoredBothModels ? "badge-teal" : "badge-amber"}">${row.creatorFavoredBothModels ? "Yes (Both > 1)" : "Check"}</span></td>
              </tr>
            `).join("")}
          </tbody>
        </table>
      </div>` : ""}
    </div>

    <div class="table-wrap">
      <table class="data-table h3-cell-table">
        <thead>
          <tr>
            <th>Compiled Cell</th>
            <th>Gross / Net Bits</th>
            <th>Compiled Odds (~)</th>
            <th>Lean Verdict</th>
            <th>What Changed?</th>
          </tr>
        </thead>
        <tbody>
          ${tbl.cells.map((cell) => {
            const sel = cell.cellId === activeCell.cellId;
            const cr = cell.status === "CreatorFavored";
            const bitsLabel = cell.creatorGrossBits != null && cell.agentGrossBits != null
              ? `${cell.creatorGrossBits}/${cell.agentGrossBits} (${cell.extraBits > 0 ? "+" : ""}${cell.extraBits})`
              : `${cell.extraBits > 0 ? "+" : ""}${cell.extraBits}`;
            return `
              <tr class="${sel ? "h3-row-active" : ""}" data-h3-row="${esc(cell.cellId)}" style="cursor:pointer;">
                <td><strong>${esc(cell.label)}</strong></td>
                <td class="badge-mono">${esc(bitsLabel)}</td>
                <td class="badge-mono"><strong>${esc(cell.posteriorOddsDecimal)} : 1</strong></td>
                <td><span class="badge ${cr ? "badge-teal" : "badge-amber"} badge-mono">${esc(cell.status)}</span></td>
                <td style="font-size:0.79rem;color:var(--text-muted);">${esc(cell.plainEnglishTakeaway)}</td>
              </tr>
            `;
          }).join("")}
        </tbody>
      </table>
    </div>
    ${matt28Rows.length ? `
    <div class="table-wrap" style="margin-top:0.85rem;">
      <p class="h3-toggle-hint" style="margin-bottom:0.35rem;"><strong>Separate + Matt 28:18 Four-Saying Sensitivity:</strong> Adding <code>R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE</code> alongside Mark 13:32, Matt 24:36, and John 14:28.</p>
      <table class="data-table h3-cell-table">
        <thead>
          <tr>
            <th>Matt 28:18 Sensitivity Cell</th>
            <th>Gross / Net Bits</th>
            <th>Compiled Odds (~)</th>
            <th>Lean Verdict</th>
            <th>Note</th>
          </tr>
        </thead>
        <tbody>
          ${matt28Rows.map((cell) => {
            const cr = cell.status === "CreatorFavored";
            const bitsLabel = cell.creatorGrossBits != null && cell.agentGrossBits != null
              ? `${cell.creatorGrossBits}/${cell.agentGrossBits} (${cell.extraBits > 0 ? "+" : ""}${cell.extraBits})`
              : `${cell.extraBits > 0 ? "+" : ""}${cell.extraBits}`;
            return `
              <tr>
                <td><strong>${esc(cell.label)}</strong></td>
                <td class="badge-mono">${esc(bitsLabel)}</td>
                <td class="badge-mono"><strong>${esc(cell.posteriorOddsDecimal)} : 1</strong></td>
                <td><span class="badge ${cr ? "badge-teal" : "badge-amber"} badge-mono">${esc(cell.status)}</span></td>
                <td style="font-size:0.79rem;color:var(--text-muted);">${esc(cell.plainEnglishTakeaway)}</td>
              </tr>
            `;
          }).join("")}
        </tbody>
      </table>
    </div>` : ""}
  `;

  card.querySelectorAll("[data-h3-create]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.h3CreationMode = btn.dataset.h3Create;
      const stillValid = tbl.cells.some((c) =>
        c.creationMode === state.h3CreationMode &&
        c.sayingMode === state.h3SayingMode &&
        c.worshipMode === state.h3WorshipMode
      );
      if (!stillValid) state.h3WorshipMode = "none";
      renderHinge3FourSayingCard();
    });
  });
  card.querySelectorAll("[data-h3-saying]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.h3SayingMode = btn.dataset.h3Saying;
      const stillValid = tbl.cells.some((c) =>
        c.creationMode === state.h3CreationMode &&
        c.sayingMode === state.h3SayingMode &&
        c.worshipMode === state.h3WorshipMode
      );
      if (!stillValid) state.h3WorshipMode = "none";
      renderHinge3FourSayingCard();
    });
  });
  card.querySelectorAll("[data-h3-worship]").forEach((btn) => {
    btn.addEventListener("click", () => {
      if (btn.disabled) return;
      state.h3WorshipMode = btn.dataset.h3Worship;
      renderHinge3FourSayingCard();
    });
  });
  card.querySelectorAll("[data-h3-row]").forEach((tr) => {
    tr.addEventListener("click", () => {
      const found = tbl.cells.find((c) => c.cellId === tr.dataset.h3Row);
      if (!found) return;
      state.h3CreationMode = found.creationMode;
      state.h3SayingMode = found.sayingMode;
      state.h3WorshipMode = found.worshipMode;
      renderHinge3FourSayingCard();
    });
  });
  card.querySelector("#loadH3CellIntoSimBtn")?.addEventListener("click", () => {
    if (!activeCell || activeCell.compiledOk === false || !activeCell.prerogativeBF) return;
    state.simProfile = {
      ...state.simProfile,
      hinge3ExtraBits: Number(activeCell.extraBits) || 0,
      hinge3CosmoBF: "1",
      hinge3MiracleBF: "1",
      hinge3PrerogativeBF: String(activeCell.prerogativeBF)
    };
    state.activePresetId = "custom";
    renderProfilePresets();
    renderSimControls();
    renderSimVerdicts();
    document.getElementById("simVerdictsGrid")?.scrollIntoView({ behavior: "smooth", block: "start" });
  });
}

function applySensitivityPerturbation({ perturbationId, changedParameter, toValue }) {
  const base = makeBaselineProfile();
  if (perturbationId === "adverse-mortal-cost") {
    base.hinge2Mode = "adverseMortal";
    base.hinge2ObservedCostRatio = toValue;
  } else if (perturbationId === "zero-reserve") {
    base.hinge5Mode = "selectivePreventionZero";
    base.hinge5ReserveWeight = toValue;
  } else if (changedParameter === "hinge4Dynamics") {
    const clean = toValue.replace(/\s*\(illustrative\)/g, "").trim();
    const [dynamics, parameter] = clean.split(" ");
    base.hinge4DynamicsType = dynamics;
    if (dynamics === "hardeningAfter") base.hinge4HardeningThreshold = parameter;
    if (dynamics === "uniformCap" && parameter) {
      [base.hinge4CapNum, base.hinge4CapDen] = parameter.split("/");
    }
  } else if (changedParameter === "hinge4SealPolicy+permitsSeal") {
    const [policy, permits] = toValue.split(", permits=");
    base.hinge4SealPolicy = policy;
    base.hinge4PermitsSeal = permits === "true";
  } else if (Object.hasOwn(base, changedParameter)) {
    switch (typeof base[changedParameter]) {
      case "boolean": base[changedParameter] = toValue === "true"; break;
      case "number": base[changedParameter] = Number(toValue); break;
      default: base[changedParameter] = toValue;
    }
  } else {
    return;
  }
  state.simProfile = base;
  state.activePresetId = "custom";
  renderProfilePresets();
  renderSimControls();
  renderSimVerdicts();
  document.getElementById("simVerdictsGrid")?.scrollIntoView({ behavior: "smooth", block: "start" });
}

function renderSensitivityTable() {
  const tbody = document.getElementById("sensitivityTableBody");
  if (!tbody) return;
  const rows = state.data?.sensitivity || [];
  tbody.innerHTML = rows.map((r) => `
    <tr>
      <td><code>${esc(r.perturbationId)}</code></td>
      <td><code>${esc(r.changedParameter)}</code></td>
      <td class="badge-mono" style="font-size:0.76rem;">${esc(r.fromValue)} -&gt; <strong>${esc(r.toValue)}</strong></td>
      <td>
        ${(r.affectedAxes || []).length
          ? r.affectedAxes.map((a) => `<span class="badge badge-crimson">${esc(a)}</span>`).join(" ")
          : `<span class="badge">None</span>`}
      </td>
      <td>
        ${(r.changedNumericAxes || []).length
          ? r.changedNumericAxes.map((a) => `<span class="badge badge-amber">${esc(a)}</span>`).join(" ")
          : `<span class="badge">None</span>`}
      </td>
      <td style="font-size:0.8rem;color:var(--text-muted);max-width:340px;">${esc(r.summary)}</td>
      <td><button type="button" class="btn btn-gold btn-xs" data-apply-pert="${esc(r.perturbationId)}">Apply</button></td>
    </tr>
  `).join("");

  tbody.querySelectorAll("[data-apply-pert]").forEach((btn) => {
    const row = rows.find((r) => r.perturbationId === btn.dataset.applyPert);
    if (row) btn.addEventListener("click", () => applySensitivityPerturbation(row));
  });
}

// ============================================================================
// 11. TAB 3: CONCLUSIONS & PROOF-DAG EXPLORER
// ============================================================================

function populateConclusionFiltersOnce() {
  const domSel = document.getElementById("concDomainFilter");
  const engSel = document.getElementById("concEngineFilter");
  if (domSel && domSel.options.length <= 1) {
    const counts = new Map();
    const labels = new Map();
    for (const c of state.data.conclusions || []) {
      counts.set(c.domainCode, (counts.get(c.domainCode) || 0) + 1);
      labels.set(c.domainCode, c.domainLabel);
    }
    const sorted = [...counts.keys()].sort();
    for (const code of sorted) {
      const opt = document.createElement("option");
      opt.value = code;
      opt.textContent = `${code}: ${labels.get(code)} (${counts.get(code)})`;
      domSel.appendChild(opt);
    }
  }
  if (engSel && engSel.options.length <= 1) {
    for (const eng of SIX_SUPER_ENGINES) {
      const opt = document.createElement("option");
      opt.value = eng.id;
      opt.textContent = `Super-Engine ${eng.number} (${eng.id}): ${eng.name} (${(state.engineMatches.get(eng.id) || []).length})`;
      engSel.appendChild(opt);
    }
  }
}

function getConclusionDegree(c) {
  const up = new Set([...(c.verifiedLeanProofDeps || []), ...(c.conceptualDependsOn || [])]).size;
  const down = (state.downstreamMap.get(c.id) || []).length;
  return up + down;
}

function renderConclusionsTab() {
  populateConclusionFiltersOnce();
  const st = state.data.stats;
  const heroMetrics = document.getElementById("conclusionsHeroMetrics");
  if (heroMetrics) {
    heroMetrics.innerHTML = `
      <div class="metric-box"><span class="metric-val">${formatNum(st.totalConclusions)}</span><span class="metric-lbl">Total Compiled</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(st.substantiveConclusions)}</span><span class="metric-lbl">Substantive</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(st.verifiedLeanProofEdges)}</span><span class="metric-lbl">Verified Edges</span></div>
      <div class="metric-box"><span class="metric-val">${formatNum(st.declaredConceptualEdges)}</span><span class="metric-lbl">Conceptual Edges</span></div>
    `;
  }

  const engineChipWrap = document.getElementById("concActiveEngineChip");
  if (engineChipWrap) {
    if (state.concEngine !== "all") {
      const eng = SIX_SUPER_ENGINES.find((e) => e.id === state.concEngine);
      engineChipWrap.classList.remove("hidden");
      engineChipWrap.innerHTML = `
        <span class="badge badge-gold">
          Filtered by Super-Engine ${eng?.number} (${esc(eng?.id)}): ${esc(eng?.name)}
          <button type="button" id="clearEngChipBtn" style="background:none;border:0;color:inherit;cursor:pointer;font-weight:700;margin-left:0.25rem;">x</button>
        </span>
      `;
      engineChipWrap.querySelector("#clearEngChipBtn")?.addEventListener("click", () => {
        state.concEngine = "all";
        const sel = document.getElementById("concEngineFilter");
        if (sel) sel.value = "all";
        renderConclusionsTab();
      });
    } else {
      engineChipWrap.classList.add("hidden");
    }
  }

  const q = state.concSearch.trim().toLowerCase();
  const engSet = state.concEngine === "all" ? null : new Set(state.engineMatches.get(state.concEngine) || []);

  let list = (state.data.conclusions || []).filter((c) => {
    if (state.concDomain !== "all" && c.domainCode !== state.concDomain) return false;
    if (state.concRole !== "all" && c.role !== state.concRole) return false;
    if (state.concProvenance !== "all" && c.provenance !== state.concProvenance) return false;
    if (state.concAxiom !== "all" && c.axiomProfile !== state.concAxiom) return false;
    if (engSet && !engSet.has(c.id)) return false;
    if (state.concLiveFlipsOnly && (!c.liveFlips || c.liveFlips.length === 0)) return false;
    if (state.concHasDepsOnly && getConclusionDegree(c) === 0) return false;
    if (q) {
      const srcStr = (c.sourceBindings || []).map((b) => b.sourceId).join(" ");
      const flipStr = [...(c.liveFlips || []), ...(c.philologicallyClosedFlips || [])].join(" ");
      const hay = `${c.id} ${c.title} ${c.formalStatement} ${c.moduleName} ${c.leanDeclaration} ${srcStr} ${flipStr}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  if (state.concSort === "degree") {
    list.sort((a, b) => getConclusionDegree(b) - getConclusionDegree(a) || a.id.localeCompare(b.id));
  } else if (state.concSort === "sources") {
    list.sort((a, b) => (b.sourceBindings?.length || 0) - (a.sourceBindings?.length || 0) || a.id.localeCompare(b.id));
  } else if (state.concSort === "flips") {
    list.sort((a, b) => (b.liveFlips?.length || 0) - (a.liveFlips?.length || 0) || a.id.localeCompare(b.id));
  } else {
    list.sort((a, b) => a.id.localeCompare(b.id));
  }

  const countEl = document.getElementById("concResultCount");
  if (countEl) countEl.textContent = `Showing ${list.length} of ${state.data.conclusions.length} conclusions`;

  const perPage = 30;
  const totalPages = Math.max(1, Math.ceil(list.length / perPage));
  if (state.concPage > totalPages) state.concPage = 1;
  const start = (state.concPage - 1) * perPage;
  const pageItems = list.slice(start, start + perPage);

  const listEl = document.getElementById("conclusionsList");
  if (!pageItems.length) {
    listEl.innerHTML = `<div class="card"><p style="margin:0;color:var(--text-muted);">No conclusions match the active filters.</p></div>`;
  } else {
    listEl.innerHTML = pageItems.map((c) => {
      const deg = getConclusionDegree(c);
      const isSel = c.id === state.selectedConclusionId;
      return `
        <article class="conc-row ${isSel ? "selected" : ""}" data-conc-id="${esc(c.id)}" tabindex="0" role="button">
          <div class="conc-row-top">
            <span class="conc-id">${esc(c.id)}</span>
            <span class="badge">${esc(c.domainCode)}</span>
            <span class="badge ${axiomBadgeClass(c.axiomProfile)}">${esc(c.axiomProfile)}</span>
            <span class="badge">${esc(c.verdictKind)}</span>
            ${c.provenanceLabel ? `<span class="badge badge-provenance">${esc(c.provenanceLabel)}</span>` : ""}
            ${c.role !== "substantive_result" ? `<span class="badge badge-violet">${esc(c.role)}</span>` : ""}
          </div>
          <h3 class="conc-row-title">${esc(c.title)}</h3>
          <div class="conc-row-meta">
            <span>${esc(c.moduleName.split(".").pop())}</span>
            <span>Sources: ${(c.sourceBindings || []).length}</span>
            <span>DAG: ${deg}</span>
            ${(c.liveFlips || []).length ? `<span style="color:var(--amber);">Live flips: ${c.liveFlips.length}</span>` : ""}
            ${(c.philologicallyClosedFlips || []).length ? `<span style="color:var(--crimson);">Closed flips: ${c.philologicallyClosedFlips.length}</span>` : ""}
          </div>
        </article>
      `;
    }).join("");

    listEl.querySelectorAll(".conc-row").forEach((row) => {
      const select = () => {
        selectConclusion(row.dataset.concId, true);
      };
      row.addEventListener("click", select);
      row.addEventListener("keydown", (ev) => {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          select();
        }
      });
    });
  }

  renderPagination("conclusionsPagination", state.concPage, totalPages, (next) => {
    state.concPage = next;
    renderConclusionsTab();
    document.getElementById("panel-conclusions")?.scrollIntoView({ behavior: "smooth", block: "start" });
  });

  renderConclusionInspector();
}

function selectConclusion(id, openModalIfMobile = false) {
  if (!state.conclusionMap.has(id)) return;
  if (state.selectedConclusionId && state.selectedConclusionId !== id) {
    state.inspectorHistory.push(state.selectedConclusionId);
    if (state.inspectorHistory.length > 25) state.inspectorHistory.shift();
  }
  state.selectedConclusionId = id;
  const hash = routeHash("conclusions", id);
  if (location.hash !== hash) history.pushState(null, "", hash);
  document.querySelectorAll(".conc-row").forEach((el) => {
    el.classList.toggle("selected", el.dataset.concId === id);
  });
  renderConclusionInspector();
  if (openModalIfMobile && window.innerWidth <= 1120) {
    openInspectorModal();
  }
}

function openConclusionInTab(id) {
  if (!state.conclusionMap.has(id)) return;
  navigate("conclusions", id);
}

function buildConclusionDetailHtml(c) {
  const relPath = moduleToPath(c.moduleName);
  const githubUrl = `${REPO_GITHUB_BLOB}${relPath}`;
  const upVerified = new Set(c.verifiedLeanProofDeps || []);
  const upConceptual = new Set(c.conceptualDependsOn || []);
  const allUpstream = [...new Set([...upVerified, ...upConceptual])].map((id) => ({
    id,
    verified: upVerified.has(id),
    conceptual: upConceptual.has(id)
  }));
  const downstream = state.downstreamMap.get(c.id) || [];

  const bindingsHtml = (c.sourceBindings || []).length
    ? c.sourceBindings.map((b) => {
        const src = state.sourceMap.get(b.sourceId);
        const payload = src?.payload || {};
        const origText = payload.originalText || payload.originalExcerpt || "";
        const translit = payload.transliteration || "";
        const rtl = isRtlLanguage(payload.language);
        const bounds = Array.isArray(payload.quantitativeBounds) ? payload.quantitativeBounds.slice(0, 3) : [];
        return `
          <div class="bound-source-card">
            <div style="display:flex;justify-content:space-between;align-items:center;gap:0.4rem;flex-wrap:wrap;">
              <button type="button" class="btn btn-ghost btn-xs" data-open-source="${esc(b.sourceId)}" style="font-family:var(--font-mono);color:var(--gold-strong);">${esc(b.sourceId)}</button>
              <div style="display:flex;gap:0.3rem;flex-wrap:wrap;">
                <span class="badge ${b.isDirectEvidence ? "badge-teal" : ""}">${esc(b.kind)}</span>
                ${src ? `<span class="badge">${esc(src.kind)}</span>` : ""}
              </div>
            </div>
            ${src ? `<div style="font-weight:600;font-size:0.86rem;margin-top:0.3rem;">${esc(src.title)}</div>` : ""}
            ${origText ? `<div class="original-script" dir="${rtl ? "rtl" : "ltr"}">${esc(origText)}</div>` : ""}
            ${translit ? `<div class="translit">${esc(translit)}</div>` : ""}
            ${bounds.length ? `<div style="font-family:var(--font-mono);font-size:0.74rem;color:var(--teal);margin:0.25rem 0;">${bounds.map((qb) => `${esc(qb.label)} = ${esc(qb.point)}`).join(" | ")}</div>` : ""}
            ${payload.mathematicalStatement ? `<div style="font-size:0.78rem;color:var(--text-muted);margin:0.25rem 0;">${esc(payload.mathematicalStatement)}</div>` : ""}
            <div style="font-size:0.8rem;color:var(--text-muted);margin-top:0.25rem;"><strong>Binding role:</strong> ${esc(b.role)}</div>
            ${(b.readingIds || []).length ? `
              <div style="display:flex;gap:0.3rem;flex-wrap:wrap;margin-top:0.35rem;">
                ${b.readingIds.map((rid) => {
                  const r = state.readingMap.get(rid);
                  return `<span class="badge badge-mono" title="${esc(r?.label || rid)}">${esc(rid)}</span>`;
                }).join("")}
              </div>
            ` : ""}
          </div>
        `;
      }).join("")
    : `<p class="card-sub">No direct source bindings registered for this conclusion.</p>`;

  const liveFlipsHtml = (c.liveFlips || []).length
    ? c.liveFlips.map((rid) => {
        const r = state.readingMap.get(rid);
        return `
          <div class="phil-verdict-row constrained">
            <div><span class="badge badge-amber badge-mono">${esc(rid)}</span> ${r ? `<strong>${esc(r.label)}</strong>` : ""}</div>
            ${r?.originalBasis ? `<div style="margin-top:0.25rem;color:var(--text-muted);">${esc(r.originalBasis)}</div>` : ""}
          </div>
        `;
      }).join("")
    : `<p class="card-sub">None (invariant across registered live rival readings).</p>`;

  const closedFlipsHtml = (c.philologicallyClosedFlips || []).length
    ? c.philologicallyClosedFlips.map((rid) => {
        const r = state.readingMap.get(rid);
        return `
          <div class="phil-verdict-row ruled-out">
            <div><span class="badge badge-crimson badge-mono">${esc(rid)}</span> <span class="badge badge-crimson">Philologically Closed</span> ${r ? `<strong>${esc(r.label)}</strong>` : ""}</div>
            ${r?.originalBasis ? `<div style="margin-top:0.25rem;color:var(--text-muted);">${esc(r.originalBasis)}</div>` : ""}
          </div>
        `;
      }).join("")
    : `<p class="card-sub">None.</p>`;

  return `
    <div>
      <div style="display:flex;justify-content:space-between;align-items:center;gap:0.5rem;flex-wrap:wrap;margin-bottom:0.45rem;">
        <div style="display:flex;gap:0.35rem;flex-wrap:wrap;align-items:center;">
          <span class="badge badge-gold badge-mono" style="font-size:0.82rem;">${esc(c.id)}</span>
          <span class="badge">${esc(c.domainCode)}: ${esc(c.domainLabel)}</span>
          <span class="badge ${axiomBadgeClass(c.axiomProfile)}">${esc(c.axiomProfile)}</span>
          <span class="badge badge-violet">${esc(c.role)}</span>
        </div>
        ${state.inspectorHistory.length ? `<button type="button" class="btn btn-ghost btn-xs" data-inspector-back>&lt;- Back (${state.inspectorHistory[state.inspectorHistory.length - 1]})</button>` : ""}
      </div>

      <h3 style="margin:0 0 0.45rem;font-family:var(--font-serif);font-size:1.28rem;line-height:1.3;">${esc(c.title)}</h3>
      <div style="display:flex;gap:0.35rem;flex-wrap:wrap;margin-bottom:0.75rem;">
        <span class="badge">${esc(c.verdictKind)}</span>
        ${c.provenanceLabel ? `<span class="badge badge-provenance">Provenance: ${esc(c.provenanceLabel)}</span>` : ""}
        <span class="badge badge-mono">Axioms: ${(c.usedAxioms || []).length ? esc(c.usedAxioms.join(", ")) : "none (pure constructive)"}</span>
      </div>

      <blockquote class="prose-quote">${esc(c.formalStatement)}</blockquote>

      <div class="inspector-section">
        <h4>Boundary &amp; Scope Note</h4>
        <p class="boundary-box">${esc(c.boundaryNote)}</p>
      </div>

      <div class="inspector-section">
        <div class="copy-bar">
          <h4 style="margin:0;">Lean 4 Declaration &amp; Type Signature</h4>
          <div style="display:flex;gap:0.35rem;">
            <button type="button" class="btn btn-ghost btn-xs" data-copy-decl="${esc(c.leanDeclaration)}">Copy Decl</button>
            <button type="button" class="btn btn-gold btn-xs" data-copy-sig="1">Copy Type Signature</button>
          </div>
        </div>
        <div style="font-family:var(--font-mono);font-size:0.78rem;margin-bottom:0.4rem;word-break:break-all;">
          <strong>Declaration:</strong> <code>${esc(c.leanDeclaration)}</code>
        </div>
        <div style="font-size:0.8rem;margin-bottom:0.55rem;display:flex;gap:0.7rem;flex-wrap:wrap;">
          <span><strong>Module:</strong> <a href="../${esc(relPath)}" target="_blank" rel="noopener noreferrer"><code>${esc(relPath)}</code></a></span>
          <a href="${esc(githubUrl)}" target="_blank" rel="noopener noreferrer">View on GitHub -&gt;</a>
        </div>
        <pre class="lean-sig-box">${esc(c.leanTypeSignature)}</pre>
      </div>

      <div class="inspector-section">
        <h4>Interactive Local Proof-Dependency Graph (${allUpstream.length} Upstream, ${downstream.length} Downstream)</h4>
        <div class="dag-legend">
          <span class="dag-legend-item"><span class="dag-line-verified"></span> Verified Lean proof edge</span>
          <span class="dag-legend-item"><span class="dag-line-conceptual"></span> Declared conceptual edge</span>
          <span class="dag-legend-item" style="color:var(--gold);">Click any neighbor node to navigate</span>
        </div>
        <div class="dag-svg-wrap" id="localDagMount">
          ${buildLocalDagSvg(c, allUpstream, downstream)}
        </div>
      </div>

      <div class="inspector-section">
        <h4>Live Reading Flips (${(c.liveFlips || []).length})</h4>
        ${liveFlipsHtml}
        <h4 style="margin-top:0.85rem;">Philologically Closed Flips (${(c.philologicallyClosedFlips || []).length})</h4>
        ${closedFlipsHtml}
      </div>

      <div class="inspector-section">
        <h4>Bound Primary Sources (${(c.sourceBindings || []).length})</h4>
        ${bindingsHtml}
      </div>
    </div>
  `;
}

function buildLocalDagSvg(center, upstream, downstream) {
  if (!upstream.length && !downstream.length) {
    return `<p class="card-sub" style="padding:0.7rem;text-align:center;">Standalone conclusion node (zero upstream or downstream conclusion edges in registry).</p>`;
  }
  const maxRows = Math.max(1, upstream.length, downstream.length);
  const rowH = 54;
  const padY = 24;
  const height = Math.max(150, maxRows * rowH + padY * 2);
  const width = 620;
  const nodeW = 158;
  const nodeH = 42;
  const xUp = 16;
  const xCenter = 231;
  const xDown = 446;
  const yCenter = height / 2 - nodeH / 2;

  const yPos = (idx, total) => {
    if (total === 1) return height / 2 - nodeH / 2;
    const span = (total - 1) * rowH;
    const top = (height - span - nodeH) / 2;
    return top + idx * rowH;
  };

  let paths = "";
  let nodes = "";

  // Upstream edges & nodes
  upstream.forEach((u, i) => {
    const yu = yPos(i, upstream.length);
    const x1 = xUp + nodeW;
    const y1 = yu + nodeH / 2;
    const x2 = xCenter;
    const y2 = yCenter + nodeH / 2;
    const mx = (x1 + x2) / 2;
    const stroke = u.verified ? "var(--teal)" : "var(--text-dim)";
    const dash = u.verified ? "" : `stroke-dasharray="5 4"`;
    const sw = u.verified ? "2.2" : "1.5";
    const marker = u.verified ? "url(#dagArrowTeal)" : "url(#dagArrowSlate)";
    paths += `<path d="M ${x1} ${y1} C ${mx} ${y1}, ${mx} ${y2}, ${x2} ${y2}" fill="none" stroke="${stroke}" stroke-width="${sw}" ${dash} marker-end="${marker}"/>`;
    const obj = state.conclusionMap.get(u.id);
    const titleShort = (obj?.title || u.id).slice(0, 24) + ((obj?.title || "").length > 24 ? "..." : "");
    nodes += `
      <g class="dag-node" data-dag-nav="${esc(u.id)}" transform="translate(${xUp}, ${yu})">
        <title>${esc(u.id)}: ${esc(obj?.title || "")}</title>
        <rect width="${nodeW}" height="${nodeH}" rx="7" fill="var(--bg-card)" stroke="${u.verified ? "var(--teal)" : "var(--border-strong)"}" stroke-width="1.4"/>
        <text x="9" y="17" fill="var(--gold-strong)" font-size="10.5" font-weight="700" font-family="var(--font-mono)">${esc(u.id)}</text>
        <text x="9" y="32" fill="var(--text-muted)" font-size="9.5" font-family="var(--font-sans)">${esc(titleShort)}</text>
      </g>
    `;
  });

  // Downstream edges & nodes
  downstream.forEach((d, i) => {
    const yd = yPos(i, downstream.length);
    const x1 = xCenter + nodeW;
    const y1 = yCenter + nodeH / 2;
    const x2 = xDown;
    const y2 = yd + nodeH / 2;
    const mx = (x1 + x2) / 2;
    const stroke = d.verified ? "var(--teal)" : "var(--text-dim)";
    const dash = d.verified ? "" : `stroke-dasharray="5 4"`;
    const sw = d.verified ? "2.2" : "1.5";
    const marker = d.verified ? "url(#dagArrowTeal)" : "url(#dagArrowSlate)";
    paths += `<path d="M ${x1} ${y1} C ${mx} ${y1}, ${mx} ${y2}, ${x2} ${y2}" fill="none" stroke="${stroke}" stroke-width="${sw}" ${dash} marker-end="${marker}"/>`;
    const obj = state.conclusionMap.get(d.id);
    const titleShort = (obj?.title || d.id).slice(0, 24) + ((obj?.title || "").length > 24 ? "..." : "");
    nodes += `
      <g class="dag-node" data-dag-nav="${esc(d.id)}" transform="translate(${xDown}, ${yd})">
        <title>${esc(d.id)}: ${esc(obj?.title || "")}</title>
        <rect width="${nodeW}" height="${nodeH}" rx="7" fill="var(--bg-card)" stroke="${d.verified ? "var(--teal)" : "var(--border-strong)"}" stroke-width="1.4"/>
        <text x="9" y="17" fill="var(--gold-strong)" font-size="10.5" font-weight="700" font-family="var(--font-mono)">${esc(d.id)}</text>
        <text x="9" y="32" fill="var(--text-muted)" font-size="9.5" font-family="var(--font-sans)">${esc(titleShort)}</text>
      </g>
    `;
  });

  // Center selected node
  const cShort = center.title.slice(0, 22) + (center.title.length > 22 ? "..." : "");
  nodes += `
    <g transform="translate(${xCenter}, ${yCenter})">
      <title>${esc(center.id)}: ${esc(center.title)}</title>
      <rect width="${nodeW}" height="${nodeH}" rx="8" fill="var(--gold-soft)" stroke="var(--gold)" stroke-width="2.2"/>
      <text x="9" y="17" fill="var(--gold-strong)" font-size="11" font-weight="700" font-family="var(--font-mono)">${esc(center.id)}</text>
      <text x="9" y="32" fill="var(--text)" font-size="9.5" font-weight="600" font-family="var(--font-sans)">${esc(cShort)}</text>
    </g>
  `;

  return `
    <svg viewBox="0 0 ${width} ${height}" width="100%" style="min-width:520px;display:block;">
      <defs>
        <marker id="dagArrowTeal" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--teal)"/>
        </marker>
        <marker id="dagArrowSlate" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--text-dim)"/>
        </marker>
      </defs>
      ${paths}
      ${nodes}
    </svg>
  `;
}

function wireInspectorEvents(container, c) {
  container.querySelectorAll("[data-dag-nav]").forEach((g) => {
    g.addEventListener("click", () => selectConclusion(g.dataset.dagNav, false));
  });
  container.querySelector("[data-inspector-back]")?.addEventListener("click", () => {
    const prev = state.inspectorHistory.pop();
    if (prev && state.conclusionMap.has(prev)) {
      state.selectedConclusionId = prev;
      history.replaceState(null, "", routeHash("conclusions", prev));
      renderConclusionsTab();
      if (!document.getElementById("inspectorModal").classList.contains("hidden")) {
        openInspectorModal();
      }
    }
  });
  container.querySelector("[data-copy-decl]")?.addEventListener("click", (ev) => {
    copyText(c.leanDeclaration, ev.currentTarget);
  });
  container.querySelector("[data-copy-sig]")?.addEventListener("click", (ev) => {
    copyText(c.leanTypeSignature, ev.currentTarget);
  });
  container.querySelectorAll("[data-open-source]").forEach((btn) => {
    btn.addEventListener("click", () => {
      navigate("sources", btn.dataset.openSource);
    });
  });
}

function renderConclusionInspector() {
  const c = state.conclusionMap.get(state.selectedConclusionId);
  const desktopMount = document.getElementById("conclusionDetailContent");
  if (!desktopMount) return;
  if (!c) {
    desktopMount.innerHTML = state.selectedConclusionId ? unresolved("conclusion", state.selectedConclusionId)
      : '<div class="empty-inspector"><h3>Select a Conclusion</h3><p>Click any conclusion to inspect its Lean 4 signature and proof DAG.</p></div>';
    return;
  }
  const html = buildConclusionDetailHtml(c);
  desktopMount.innerHTML = html;
  wireInspectorEvents(desktopMount, c);

  // Sync modal if currently open
  const modal = document.getElementById("inspectorModal");
  if (modal && !modal.classList.contains("hidden")) {
    const mTitle = document.getElementById("modalTitle");
    const mBody = document.getElementById("modalBodyContent");
    if (mTitle) mTitle.textContent = `${c.id}: ${c.domainLabel}`;
    if (mBody) {
      mBody.innerHTML = html;
      wireInspectorEvents(mBody, c);
    }
  }
}

function openInspectorModal() {
  const c = state.conclusionMap.get(state.selectedConclusionId);
  if (!c) return;
  const modal = document.getElementById("inspectorModal");
  const mTitle = document.getElementById("modalTitle");
  const mBody = document.getElementById("modalBodyContent");
  mTitle.textContent = `${c.id}: ${c.domainLabel}`;
  mBody.innerHTML = buildConclusionDetailHtml(c);
  wireInspectorEvents(mBody, c);
  modal.classList.remove("hidden");
  if (!modal.open) modal.showModal();
  document.getElementById("closeModalBtn").focus();
}

function closeInspectorModal() {
  const modal = document.getElementById("inspectorModal");
  if (modal?.open) modal.close();
  modal?.classList.add("hidden");
}

// ============================================================================
// 12. TAB 4: ONE-REALITY CONSTRAINT OBSERVATORY
// ============================================================================

function metricBoxes(pairs) {
  return pairs.map(([value, label]) => `<div class="metric-box"><span class="metric-val">${esc(value)}</span><span class="metric-lbl">${esc(label)}</span></div>`).join("");
}

function unresolved(kind, id) {
  return `<p class="missing-record" role="note">Unresolved ${esc(kind)}: <code>${esc(id || "(missing ID)")}</code></p>`;
}

function witnessCard(name, witnesses) {
  const w = witnesses.get(name);
  if (!name || !w?.moduleName || !w.leanTypeSignature || !w.axiomProfile) return unresolved("audited witness", name);
  return `<details class="audit-witness"><summary><code>${esc(name)}</code></summary>
    <pre>${esc(w.leanTypeSignature)}</pre>
    <div class="chip-group"><span class="badge ${axiomBadgeClass(w.axiomProfile)}">Axioms: ${esc(w.axiomProfile)}</span>
    <a href="${REPO_GITHUB_BLOB}${esc(moduleToPath(w.moduleName))}" target="_blank" rel="noopener noreferrer">${esc(w.moduleName)}.lean</a></div>
    ${w.usedAxioms?.length ? `<p class="muted-note">${w.usedAxioms.map(esc).join(", ")}</p>` : ""}</details>`;
}

function sourceButton(id, label = id) {
  return state.sourceMap.has(id)
    ? `<button type="button" class="btn btn-sm" data-source-detail="${esc(id)}" aria-haspopup="dialog">${esc(label)}</button>`
    : unresolved("source", id);
}

function bridgeButton(id) {
  return `<button type="button" class="btn btn-sm" data-bridge-engine="${esc(id)}">${esc(id)}</button>`;
}

function noteSection(title, value) {
  const prose = Array.isArray(value) ? value : [value];
  return `<section class="evidence-note"><h4>${esc(title)}</h4>${prose.length
    ? prose.map(p => `<p>${esc(p || "None listed.")}</p>`).join("") : "<p>None listed.</p>"}</section>`;
}

function renderObservatoryTab() {
  const arch = state.data?.oneRealityArchitecture;
  const heroMetrics = document.getElementById("observatoryHeroMetrics");
  if (heroMetrics && arch) {
    const transfers = arch.constraintTransfers || [];
    const certifiedEmp = (arch.bridgeCensus || []).filter((b) => b.hasEmpiricalCertificate).length;
    heroMetrics.innerHTML = metricBoxes([
      [transfers.length, "Cross-Layer Transfers"],
      [(arch.canonicalNodes || []).length, "Purpose Tower Rungs"],
      [certifiedEmp, "Verified Empirical Evals"],
      [(state.data?.oneRealityBridgeCatalog || []).length, "Reality-to-Text Bridges"]
    ]);
  }
  const heading = document.getElementById("bridgeCatalogHeading");
  const totalBridges = (state.data?.oneRealityBridgeCatalog || []).length;
  if (heading && totalBridges) {
    heading.textContent = `${totalBridges} Forward, Inverse & Diagnostic Reality-to-Text Bridges`;
  }
  renderOneRealityObservatory();
  renderOneRealityBridgeCatalog();
}

function transferBadgeClass(kind) {
  if (kind === "forbids") return "badge-crimson";
  if (kind === "prices") return "badge-amber";
  if (kind === "shapes") return "badge-teal";
  return "badge-violet";
}

function renderOneRealityObservatory() {
  const card = document.getElementById("oneRealityObservatoryCard");
  if (!card) return;
  const arch = state.data?.oneRealityArchitecture;
  if (!arch) {
    card.classList.add("hidden");
    return;
  }
  card.classList.remove("hidden");

  const transfersAll = arch.constraintTransfers || [];
  const activeFilter = state.transferKindFilter || "all";
  const transfers = activeFilter === "all"
    ? transfersAll
    : transfersAll.filter((t) => t.kind === activeFilter);

  const heart = arch.empiricalHeartDiscovery || null;
  const solver = arch.inverseSolver || { models: [] };
  const models = solver.models || [];
  const evalModel = (m) => {
    const failReasons = [];
    if (state.invToggleE && !m.satisfiesE) failReasons.push("Excluded by E (Empirical reality)");
    if (state.invToggleS && !m.satisfiesS) failReasons.push("Excluded by S (Secondary causation)");
    if (state.invToggleN && !m.satisfiesN) failReasons.push("Excluded by N (Non-fungible standing)");
    if (state.invToggleR && !m.satisfiesR) failReasons.push("Excluded by R (Common-Root Purpose)");
    return { ...m, survives: failReasons.length === 0, failReasons };
  };
  const evaluated = models.map(evalModel);
  const surviving = evaluated.filter((m) => m.survives);

  const activeSetLabel = [
    state.invToggleE ? "E" : null,
    state.invToggleS ? "S" : null,
    state.invToggleN ? "N" : null,
    state.invToggleR ? "R" : null
  ].filter(Boolean).join(" + ") || "None (All 8 unconstrained)";

  const sil = arch.silhouetteIdentifiability || null;
  const frontier = arch.intersectionFrontier || null;
  const eqClasses = solver.equivalenceClasses || [];
  const certifiedEmpCount = (arch.bridgeCensus || []).filter((b) => b.hasEmpiricalCertificate).length;

  card.innerHTML = `
    ${frontier ? `
    <div class="h3-plain-intro" id="intersectionFrontierPanel" style="margin-bottom:1rem;">
      <strong>One-Reality Intersection Frontier Capstone (<code>${esc(frontier.theoremRef)}</code>):</strong>
      <strong>${frontier.strataCount}</strong> reality strata,
      <strong>${frontier.crossScaleOperatorCount}</strong> cross-scale operators (each proved across &ge; 3 strata),
      <strong>${frontier.matrixCellCount}</strong> directed 12x12 matrix cells,
      <strong>${frontier.universalInvariantCount}</strong> universal rival-invariant laws,
      <strong>${frontier.openResidualCoordinateCount}</strong> surviving residual open coordinates,
      <strong>${frontier.newlyConnectedStrandedIslands}</strong> newly wired stranded frontier islands, and
      <strong>${frontier.totalVerifiedTransfers}</strong> verified cross-layer constraint transfers (zero worldview scoreboards, zero custom axioms).
    </div>` : ""}
    <div class="h3-plain-intro" id="v1ArchitecturalCapstonesPanel" style="margin-bottom:1rem;">
      <p style="margin:0 0 0.45rem;"><strong>Four Pillars &amp; Locked v1 Capstones:</strong> DDF's systems-theology spine couples the <strong>Four Pillars of the Metaphysical Silhouette and Finality Stack</strong> (Grounding-as-GL Aseity, 16-Switch Modal Collapse Classifier, <code>L0..L3</code> vs. <code>L4</code> Bisimulation Curtain, and Hinge 4 Voluntary-Seal Trilemma / All-Order Renyi Reserve Cap), carrier-parametric <code>GeneralCosmos</code> forcing from five source-free grounding laws, the 8-Account Theodicy Arena with pre-human animal companion, 6-way operational Super-Engine independence, and promoted combinatorics/quantum bounds.</p>
      <div class="chip-group">
        ${[
          ["K.ONT.033", "Four Pillars"],
          ["K.ONT.038", "6-Engine Unification"],
          ["K.ONT.041", "Carrier-Parametric Forcing"],
          ["K.SUF.018", "8-Account Theodicy & 6-Way Indep."],
          ["K.HNG.047", "Hinge 3 1,536-Case Audit"],
          ["K.PHY.051", "OneHistory 4-Port Compression"],
          ["K.MAT.103", "Combinatorial Governance"],
          ["K.INS.068", "64-Pattern Execution Bridge"]
        ].filter(([cid]) => state.conclusionMap.has(cid)).map(([cid, lbl]) =>
          `<button type="button" class="btn btn-ghost btn-xs" data-conclusion-id="${esc(cid)}">${esc(cid)}: ${esc(lbl)}</button>`
        ).join("")}
      </div>
    </div>
    <div class="card-header">
      <div>
        <span class="kicker">Cross-Layer Constraint Intersection: What Everything Agrees On &amp; What Remains Open</span>
        <h3>Verified Cross-Layer Constraint Transfers (${transfersAll.length})</h3>
        <p class="card-sub">Every transfer below links a verified Lean source law to a target-domain consequence inside one shared reality, explicitly stating what it <strong>Forbids</strong>, what it <strong>Prices</strong>, what it <strong>Shapes</strong>, what it <strong>Leaves Open</strong>, and its validity regime.</p>
      </div>
      <div class="chip-group" role="group" aria-label="Filter constraint transfers by kind">
        ${["all", "forbids", "prices", "shapes", "leaves_open"].map((k) => {
          const lbl = k === "all" ? `All (${transfersAll.length})`
            : k === "forbids" ? `Forbids (${transfersAll.filter((t) => t.kind === "forbids").length})`
            : k === "prices" ? `Prices (${transfersAll.filter((t) => t.kind === "prices").length})`
            : k === "shapes" ? `Shapes (${transfersAll.filter((t) => t.kind === "shapes").length})`
            : `Leaves Open (${transfersAll.filter((t) => t.kind === "leaves_open").length})`;
          return `<button type="button" class="chip ${activeFilter === k ? "active" : ""}" data-xfer-kind="${k}">${lbl}</button>`;
        }).join("")}
      </div>
    </div>

    <div class="table-wrap" style="margin-bottom:1.1rem;">
      <table class="data-table" id="constraintTransfersTable">
        <thead>
          <tr><th>ID</th><th>Kind</th><th>Direction Across Tower</th><th>Eliminates / Constrains</th><th>Effect &amp; Residual Open Space</th><th>Lean Theorems &amp; Regime</th></tr>
        </thead>
        <tbody>
          ${transfers.map((t) => `
            <tr>
              <td><code>${esc(t.bridgeId)}</code></td>
              <td><span class="badge ${transferBadgeClass(t.kind)}">${esc(t.kindLabel)}</span></td>
              <td style="font-size:0.78rem;"><strong>${esc(t.sourceNode)}</strong> -&gt; <strong>${esc(t.targetNode)}</strong></td>
              <td style="font-size:0.79rem;">${(t.eliminates || []).map(esc).join("; ")}</td>
              <td style="font-size:0.79rem;">
                <div>${esc(t.pricesOrShapes)}</div>
                <div style="color:var(--text-muted);margin-top:0.2rem;"><strong>Leaves open:</strong> ${esc(t.leavesOpen)}</div>
              </td>
              <td style="font-size:0.74rem;">
                <div class="badge-mono">${esc(t.sourceLawName)}</div>
                <div class="badge-mono" style="color:var(--teal);">${esc(t.targetConsequenceName)}</div>
                <div style="color:var(--text-dim);margin-top:0.15rem;">Regime: ${esc(t.regime)}</div>
              </td>
            </tr>
          `).join("")}
        </tbody>
      </table>
    </div>

    ${heart ? `
    <h4 style="margin:0.85rem 0 0.35rem;font-size:0.82rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Worked End-to-End Empirical Discovery: UCI Heart Hospital Cohort (n = ${esc(heart.cohortSize)})</h4>
    <div class="h3-plain-intro" id="empiricalHeartDiscoveryPanel" style="margin-bottom:1rem;">
      <p style="margin:0 0 0.4rem;"><strong>${esc(heart.studyClassification)}</strong> across ${esc(heart.sites)} under frozen loss <code>${esc(heart.lossFormula)}</code> (witness: <code>${esc(heart.leanTheoremRef)}</code>).</p>
      <div class="table-wrap" style="margin:0.45rem 0;">
        <table class="data-table">
          <thead><tr><th>Policy</th><th>Loss Numerator (out of 617)</th><th>Key Structural Finding</th></tr></thead>
          <tbody>
            <tr><td><strong>Refer Everyone</strong></td><td class="badge-mono"><strong>${esc(heart.referAllLoss)}</strong></td><td>Proved unique deterministic minimum among all 16 two-flag rules when uncapped</td></tr>
            <tr><td>Cleveland Logistic Baseline</td><td class="badge-mono">${esc(heart.logisticBaselineLoss)}</td><td>Beats all rule-based heuristics (527 referrals, 19 missed positives)</td></tr>
            <tr><td>Concurrent Rule (Symptom or Biomarker)</td><td class="badge-mono">${esc(heart.concurrentRuleLoss)}</td><td>Crossover: ${esc(heart.crossoverCostRatio)}</td></tr>
            <tr><td>Biomarker Rule Only</td><td class="badge-mono">${esc(heart.biomarkerOnlyLoss)}</td><td>Site reversal: ${esc(heart.hungaryReversal)}</td></tr>
            <tr><td>Symptom Rule Only</td><td class="badge-mono">${esc(heart.symptomOnlyLoss)}</td><td>Highest miss burden (342 missed positives)</td></tr>
          </tbody>
        </table>
      </div>
      <p style="margin:0.4rem 0 0;"><strong>Cross-layer discovery (Information + Capacity + Care):</strong> Conditional symptom information is certified at <strong>${esc(heart.symptomConditionalInfoBits)}</strong>. When uncapped, that information does not change the optimal action (refer everyone). Adding a real clinical capacity cap unlocks its value: <strong>${esc(heart.capacityConstrainedBand)}</strong>.</p>
    </div>` : ""}

    <div class="card-header" style="margin-top:0.5rem;">
      <div>
        <span class="kicker">Parameterized Inverse Order Solver &amp; Galois Feasibility Sieve</span>
        <h3>Multi-Policy Constraint Intersection (${surviving.length} / ${evaluated.length} Survive)</h3>
        <p class="card-sub">Toggle each constraint family below to see what empirical reality (<code>E</code>) alone eliminates versus secondary causation (<code>S</code>), Normative Postulate <code>N</code> (derived directly from <code>permutation_invariant_aggregate_cannot_certify_N</code>), and Common-Root Purpose (<code>R</code>). Each candidate is a multi-policy family requiring one shared policy across all active observations.</p>
      </div>
      <span class="badge badge-teal badge-mono">${surviving.length} / ${evaluated.length} Survive (${esc(activeSetLabel)})</span>
    </div>

    <div class="h3-plain-intro">
      <p><strong>Constraint intersection (not a debate scoreboard):</strong> Every order hypothesis is checked across parameterized multi-policy realizations using one shared policy for all active constraints. The lower-layer impossibility theorem <code>permutation_invariant_aggregate_cannot_certify_N</code> directly eliminates anonymous aggregate orders whenever bearer-specific standing (<strong>N</strong>) is required. Across all 6 binary checks, the 8 families partition into <strong>${eqClasses.length} equivalence classes</strong>; under <strong>E + S + N + R</strong>, both <em>Impersonal Bearer-Sensitive Order</em> and <em>Personal Logos (Constrained Corner)</em> survive, leaving foundational subjecthood genuinely open on those constraints alone.</p>
    </div>

    <div class="inverse-solver-toggles" role="group" aria-label="Toggle inverse solver constraints">
      <button type="button" class="chip ${state.invToggleE ? "active" : ""}" data-inv-toggle="E" aria-pressed="${state.invToggleE}">
        E: Empirical Reality (Laws, Innocent &amp; Deep-Time Suffering, Nonbelief)
      </button>
      <button type="button" class="chip ${state.invToggleS ? "active" : ""}" data-inv-toggle="S" aria-pressed="${state.invToggleS}">
        S: Genuine Secondary Causation
      </button>
      <button type="button" class="chip ${state.invToggleN ? "active" : ""}" data-inv-toggle="N" aria-pressed="${state.invToggleN}">
        N: Non-Fungible Individual Standing (Normative Postulate)
      </button>
      <button type="button" class="chip ${state.invToggleR ? "active" : ""}" data-inv-toggle="R" aria-pressed="${state.invToggleR}">
        R: Common-Root Axiom of Purpose (Model Predicate)
      </button>
    </div>

    <div class="inverse-model-grid">
      ${evaluated.map((m) => `
        <article class="inverse-model-card ${m.survives ? "surviving" : "excluded"}">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:0.35rem;">
            <strong>${esc(m.label)}</strong>
            <span class="badge ${m.survives ? "badge-teal" : "badge-crimson"}">${m.survives ? "Survives" : "Excluded"}</span>
          </div>
          <div style="font-size:0.76rem;color:var(--text-muted);">
            ${m.survives ? "Consistent with every active constraint." : m.failReasons.map(esc).join("; ")}
          </div>
        </article>
      `).join("")}
    </div>

    ${sil ? `
    <h4 style="margin:0.85rem 0 0.35rem;font-size:0.82rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Silhouette Identifiability, Prefix-Coded Grammars &amp; Evidence Ledger</h4>
    <div class="h3-plain-intro" id="silhouetteIdentifiabilityPanel" style="margin-bottom:0.85rem;">
      <p style="margin:0 0 0.35rem;"><strong>Linear Room Reconstruction:</strong> ${esc(sil.linearRoomRecovered)}</p>
      <p style="margin:0 0 0.35rem;"><strong>Adverse Realities Never Filtered:</strong> ${esc(sil.adverseNotFilterable)}</p>
      <p style="margin:0 0 0.35rem;"><strong>Cross-Domain Joint Coupling:</strong> ${esc(sil.jointCouplingFixture)}</p>
      <p style="margin:0 0 0.35rem;"><strong>Prefix-Coded Grammars &amp; Study Ledger:</strong> Bidirectional prefix-code margin certified at <strong>${esc(sil.grammarBidirectionalBoundBits)} bits</strong> (<code>d_GH + d_HG</code>; non-vacuous decisive transfer verified on 3-variable truth tables). Evidence ledger today: <strong>${esc(sil.completedProspectiveStudiesCount ?? 1)}</strong> completed prospective trial (Benson 2006 STEP prayer trial, null/adverse), <strong>${esc(sil.retrospectiveExternalBenchmarksCount ?? 1)}</strong> verified retrospective external-cohort decision-rule benchmark (UCI Heart n=617), and <strong>${esc(sil.frozenDdfForecastTestsCount ?? 0)}</strong> prospective tests of a frozen supernatural sign forecast.</p>
      <ul style="margin:0.25rem 0 0 1.1rem;padding:0;font-size:0.8rem;">
        ${(sil.mandatoryFixtures || []).map((fx) => `<li>${esc(fx)}</li>`).join("")}
      </ul>
      ${Array.isArray(arch.signAndHistoricalLedger) && arch.signAndHistoricalLedger.length ? `
      <div class="table-wrap" style="margin-top:0.75rem;">
        <table class="data-table">
          <thead>
            <tr><th>Record ID</th><th>Mode</th><th>Study / Historical Record</th><th>Frozen Forecast</th><th>Prospective Eligible</th></tr>
          </thead>
          <tbody>
            ${arch.signAndHistoricalLedger.map((r) => `
              <tr>
                <td><code>${esc(r.recordId)}</code></td>
                <td><span class="badge">${esc(r.mode)}</span></td>
                <td style="font-size:0.79rem;">${esc(r.label)}</td>
                <td class="badge-mono">${r.forecastFrozen ? "Yes" : "No"}</td>
                <td><span class="badge ${r.eligibleForProspectiveConfirmation ? "badge-teal" : "badge-amber"}">${r.eligibleForProspectiveConfirmation ? "Eligible" : "Retrodictive / Pending"}</span></td>
              </tr>
            `).join("")}
          </tbody>
        </table>
      </div>` : ""}
    </div>` : ""}

    <h4 style="margin:0.85rem 0 0.35rem;font-size:0.82rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Canonical 11-Node One-Reality Purpose Tower</h4>
    <div class="tower-strip">
      ${(arch.canonicalNodes || []).map((n) => `<span class="badge" title="${esc(n.code)}">${esc(n.label)}</span>`).join("")}
    </div>

    <h4 style="margin:0.85rem 0 0.35rem;font-size:0.82rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Typed Bridge Constitution Census (${(arch.bridgeCensus || []).length} Audited Bridges, ${certifiedEmpCount} Verified Empirical Evaluation)</h4>
    <div class="table-wrap" style="margin-bottom:1rem;">
      <table class="data-table">
        <thead>
          <tr><th>Bridge ID</th><th>Bridge Description</th><th>Declared Tier</th><th>Effective Audited Tier</th><th>Outcome / Metric</th><th>Predictive Ratio &amp; Transfers</th></tr>
        </thead>
        <tbody>
          ${(arch.bridgeCensus || []).map((b) => {
            const demoted = b.declaredTier !== b.effectiveTier;
            const prText = b.predictiveRatio ? `LR=${b.predictiveRatio}` : "structural / non-predictive";
            const xferText = b.transferCount ? ` (${b.transferCount} transfer)` : "";
            return `
              <tr>
                <td><code>${esc(b.bridgeId)}</code></td>
                <td>${esc(b.label)}</td>
                <td style="font-size:0.78rem;">${esc(b.declaredTier)}</td>
                <td><span class="badge ${demoted ? "badge-crimson" : b.effectiveTier.includes("Structural") ? "badge-violet" : "badge-teal"}">${esc(b.effectiveTier)}</span></td>
                <td class="badge-mono">${esc(b.hasEmpiricalCertificate && b.rubensteinL1Error ? `Certified L1=${b.rubensteinL1Error}` : (b.evidentialOutcome ?? (b.rubensteinL1Error ?? "none")))}</td>
                <td class="badge-mono">${esc(prText + xferText)}</td>
              </tr>
            `;
          }).join("")}
        </tbody>
      </table>
    </div>

    <h4 style="margin:0.85rem 0 0.35rem;font-size:0.82rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Scripture Starting-Point Map (Zero Prior Bonus) &amp; Hard-Text Tensions (<code>inTension</code>)</h4>
    <div class="table-wrap" style="margin-bottom:0.85rem;">
      <table class="data-table">
        <thead>
          <tr><th>Mapping ID</th><th>Passages</th><th>Extracted Candidate Rule</th><th>Target Node</th><th>Personhood Tag</th><th>Outcome</th></tr>
        </thead>
        <tbody>
          ${(arch.scriptureMetaphysicalMap || []).map((m) => `
            <tr>
              <td><code>${esc(m.mappingId)}</code></td>
              <td><strong>${esc(m.passages)}</strong></td>
              <td style="font-size:0.8rem;color:var(--text-muted);">${esc(m.extractedRule)}</td>
              <td style="font-size:0.78rem;">${esc(m.targetNode)}</td>
              <td><span class="badge badge-violet">${esc(m.rootSubjectAssumption)}</span></td>
              <td><span class="badge ${m.outcome.includes("Tension") ? "badge-crimson" : m.outcome.includes("Open") ? "badge-amber" : "badge-teal"}">${esc(m.outcome)}</span></td>
            </tr>
          `).join("")}
        </tbody>
      </table>
    </div>

    <div class="tension-grid">
      ${(arch.hardTextTensions || []).map((t) => `
        <article class="tension-card">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:0.4rem;flex-wrap:wrap;">
            <strong>${esc(t.passageRef)}</strong>
            <div style="display:flex;gap:0.35rem;flex-wrap:wrap;">
              <span class="badge ${String(t.outcome).includes("Tension") ? "badge-crimson" : "badge-amber"}">${esc(t.outcome)}</span>
              ${t.provisionalEditorialTension ? `<span class="badge badge-crimson">Provisional Editorial Tension</span>` : ""}
            </div>
          </div>
          <div><strong>Stage 1 Dossier Status (${esc(t.stage1Status)}${t.relatedDossierId ? `, ${esc(t.relatedDossierId)}` : ""}):</strong> ${esc(t.strongestReading)}</div>
          <div><strong>Collides With:</strong> <span class="badge badge-amber">${esc(t.conflictingConstraint)}</span></div>
          <p style="margin:0;color:var(--text-muted);">${esc(t.plainExplanation)}</p>
          <div style="font-size:0.76rem;">
            <strong>Symmetric Revision Paths:</strong>
            <ul style="margin:0.25rem 0 0 1.1rem;padding:0;">
              ${(t.revisionPaths || []).map((rp) => `<li>${esc(rp)}</li>`).join("")}
            </ul>
          </div>
        </article>
      `).join("")}
    </div>
  `;

  card.querySelectorAll("[data-xfer-kind]").forEach((btn) => {
    btn.addEventListener("click", () => {
      state.transferKindFilter = btn.dataset.xferKind || "all";
      renderOneRealityObservatory();
    });
  });

  card.querySelectorAll("[data-inv-toggle]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const k = btn.dataset.invToggle;
      if (k === "E") state.invToggleE = !state.invToggleE;
      if (k === "S") state.invToggleS = !state.invToggleS;
      if (k === "N") state.invToggleN = !state.invToggleN;
      if (k === "R") state.invToggleR = !state.invToggleR;
      renderOneRealityObservatory();
    });
  });
}

function renderOneRealityBridgeCatalog() {
  const grid = document.getElementById("oneRealityBridgeGrid");
  if (!grid) return;
  const rows = (state.data?.oneRealityBridgeCatalog || []).filter((b) => {
    if (state.bridgeDirection === "all") return true;
    return String(b.direction || "").startsWith(state.bridgeDirection);
  });
  grid.innerHTML = rows.map((b) => `
    <article class="bridge-card">
      <div style="display:flex;justify-content:space-between;align-items:center;gap:0.4rem;flex-wrap:wrap;">
        <span class="badge badge-gold badge-mono">${esc(b.id)}</span>
        <span class="badge">${esc(b.teleologyTier)}</span>
      </div>
      <div style="font-size:0.76rem;color:var(--teal);font-weight:600;">${esc(b.direction)} | ${esc(b.alignment)}</div>
      <div><strong>Reality / Math Anchor:</strong> ${esc(b.realityOrMathAnchor)}</div>
      <div><strong>Text / Divinity Claim:</strong> ${esc(b.divinityOrTextClaim)}</div>
      <div style="color:var(--text-muted);"><strong>Explicit Bridge:</strong> ${esc(b.bridgeAssumption)}</div>
      <div style="font-family:var(--font-mono);font-size:0.72rem;color:var(--text-dim);">Witness: <code>${esc(b.leanTheoremRef)}</code></div>
      ${b.relatedEngineIds?.length ? `<div class="chip-group">Related engines ${b.relatedEngineIds.map(bridgeButton).join("")}</div>` : ""}
    </article>
  `).join("");
}

// ============================================================================
// 13. TAB 5: SOURCES, 154 PHILOLOGY DOSSIERS & MEANING EXTRACTION
// ============================================================================

function filterChip(attribute, value, label, active, title = "") {
  return `<button type="button" class="chip ${active ? "active" : ""}" data-${attribute}="${esc(value)}" aria-pressed="${active}" title="${esc(title || label)}">${esc(label)}</button>`;
}

function traditionCard(e) {
  const {label: status, tone} = traditionVerdicts.get(e.verdictStatus) || {label: e.verdictStatus, tone: "muted"};
  const open = state.traditionId === e.id;
  return `<article class="card timeline-card tone-${tone}" id="tradition-${esc(e.id)}">
    <div class="chip-group"><span class="badge">${esc(e.eraLabel)}</span><span class="badge badge-${tone}">${esc(status)}</span></div>
    <h3>${esc(e.chronologicalOrder)}. ${esc(e.traditionName)}</h3>
    <p class="timeline-date">${esc(e.dateEnteredHistory)}</p><p>${esc(e.plainHumanSummary)}</p>
    <p><strong>Where and when</strong> ${esc(e.whereAndWhenItEntered)}</p>
    ${status !== e.verdictLabel ? `<p><strong>Formal verdict</strong> ${esc(e.verdictLabel)}</p>` : ""}
    <button type="button" class="btn btn-sm" data-tradition-id="${esc(e.id)}" aria-expanded="${open}" aria-controls="evidence-${esc(e.id)}">${open ? "Close evidence" : "Inspect evidence"}</button>
    <div id="evidence-${esc(e.id)}" ${open ? "" : "hidden"}>${open ? `
      <div class="evidence-grid">${noteSection("What Lean Proves", e.whatLeanProves)}${noteSection("What Lean Refutes or Obstructs", e.whatLeanRefutesOrObstructs)}
      ${noteSection("Open Hinges Remaining", e.openHingesRemaining)}${noteSection("Historical Drift Notes", e.keyHistoricalDriftNotes)}</div>
      <h4>Primary sources</h4><div class="chip-group">${e.primarySourceIds.map(id => sourceButton(id)).join("") || "None listed."}</div>
      <h4>Lean witnesses</h4>${e.leanWitnessTheorems.map(n => witnessCard(n, state.traditionsWitnessMap)).join("") || "None listed."}
      <h4>Related engines</h4><div class="chip-group">${e.relatedEngineIds.map(bridgeButton).join("") || "None listed."}</div>` : ""}</div>
  </article>`;
}

function traditionMatches(entry) {
  const q = state.traditionQuery.trim().toLowerCase();
  return (state.traditionEra === "all" || state.traditionEra === entry.era)
    && (state.traditionVerdict === "all" || state.traditionVerdict === entry.verdictStatus)
    && (!q || Object.values(entry).join(" ").toLowerCase().includes(q));
}

function renderTraditionsTab() {
  const matrix = state.data.christianTraditionsHistoricalMatrix;
  const filters = document.getElementById("traditionFilters");
  filters.hidden = !matrix;
  const metrics = document.getElementById("traditionMetrics");
  const count = document.getElementById("traditionCount");
  const timeline = document.getElementById("traditionTimeline");
  if (!matrix) {
    metrics.replaceChildren();
    count.textContent = "This export has no Christian traditions historical matrix.";
    timeline.replaceChildren();
    return;
  }
  const {eras, entries} = matrix;
  metrics.innerHTML = metricBoxes([[entries.length, "Movements"], [eras.length, "Historical eras"],
    ...Array.from(traditionVerdicts, ([status, v]) => [entries.filter(e => e.verdictStatus === status).length, v.metric || v.label])]);
  const roman = ["I", "II", "III", "IV", "V"];
  document.getElementById("traditionSearch").value = state.traditionQuery;
  document.getElementById("traditionEras").innerHTML = filterChip("era", "all", `All ${eras.length} Eras`, state.traditionEra === "all") +
    eras.map(e => filterChip("era", e.code, `Era ${roman[e.order - 1] || e.order}`, state.traditionEra === e.code, e.label)).join("");
  document.getElementById("traditionVerdicts").innerHTML = filterChip("verdict", "all", "All", state.traditionVerdict === "all") +
    Array.from(traditionVerdicts, ([status, v]) => filterChip("verdict", status, v.filter || v.label, state.traditionVerdict === status)).join("");
  const rows = entries.filter(traditionMatches).sort((a, b) => a.chronologicalOrder - b.chronologicalOrder);
  count.textContent = `${rows.length} of ${entries.length} movements`;
  const missing = state.traditionId && !entries.some(e => e.id === state.traditionId);
  timeline.innerHTML = (missing ? unresolved("tradition", state.traditionId) : "") +
    (rows.map(traditionCard).join("") || "<p>No movements match these filters.</p>");
}

function conclusionCard(id) {
  const c = state.conclusionMap.get(id);
  if (!c) return unresolved("conclusion", id);
  return `<button type="button" class="mini-conc-btn" data-conclusion-id="${esc(id)}"><span class="mini-conc-head">
    <strong>${esc(id)}</strong><span class="badge ${axiomBadgeClass(c.axiomProfile)}">${esc(c.axiomProfile)}</span></span>
    <span class="mini-conc-title">${esc(c.title)}</span><span class="badge">${esc(c.verdictKind)}</span></button>`;
}

function bridgePassage(id) {
  const s = state.sourceMap.get(id);
  if (s?.kind !== "Scripture") return unresolved("Scripture passage", id);
  return `<div class="bridge-passage"><h4>${esc(s.title)}</h4>${sourceBody(s)}${sourceButton(id)}</div>`;
}

function bridgeDossier(row) {
  const d = state.dossierMap.get(row.forward.dossierId);
  return d?.sourceIds?.includes(row.forward.sourceId) &&
    d.readingVerdicts?.some(v => v.readingId === row.forward.readingId) ? d : null;
}

function bridgeStudy(study) {
  const s = state.sourceMap.get(study.sourceId);
  if (s?.kind !== "Empirical") return unresolved("empirical study", study.sourceId);
  const p = s.payload || {};
  // Keep both observed horizons adjacent in the E6 retention study preview.
  const horizonLabels = ["exp1_ss_5min_recall", "exp1_st_5min_recall", "exp1_ss_1week_recall", "exp1_st_1week_recall"];
  const bounds = p.quantitativeBounds || [];
  const horizon = s.id === "SRC.EMPP.ROEDIGER.KARPICKE.2006" ? bounds.filter(b => horizonLabels.includes(b.label)) : [];
  return `<article class="study-card"><div class="chip-group">${sourceButton(s.id)}<span class="badge badge-violet">${esc(study.useAs)}</span></div>
    <h4>${esc(s.title)}</h4><p>${esc(p.citation)}</p>${noteSection("Study design", p.studyDesign)}${noteSection("Population / scope", p.sampleOrScope)}
    ${boundsTable(horizon.length ? horizon : bounds.slice(0, 5))}${sourceButton(s.id, "Inspect Full Source")}</article>`;
}

function renderForwardBridge(row) {
  const f = row.forward;
  const r = state.readingMap.get(f.readingId);
  const d = bridgeDossier(row);
  return `<section class="card"><h3>Bound passage and reading</h3>${bridgePassage(f.sourceId)}
    ${r && r.sourceId === f.sourceId ? `<section class="evidence-note"><h4>${esc(r.label)}</h4><code>${esc(r.readingId)}</code><p>${esc(r.originalBasis)}</p></section>` : unresolved("bound reading", f.readingId)}
    ${d ? `<a class="btn btn-sm" href="${routeHash("sources", "philology", d.dossierId)}">Open dossier ${esc(d.dossierId)}</a>` : unresolved("passage dossier", f.dossierId)}</section>
    <section class="card"><h3>Translation to model</h3><p>${esc(f.translationToModel)}</p>
    <h4>Primary foundation</h4>${witnessCard(f.foundation, state.bridgeWitnessMap)}
    ${f.otherFoundations.length ? `<h4>Other foundations</h4>${f.otherFoundations.map(n => witnessCard(n, state.bridgeWitnessMap)).join("")}` : ""}</section>
    <section class="card"><h3>Empirical studies</h3>${f.studies.map(bridgeStudy).join("") || "<p>None listed.</p>"}</section>`;
}

function renderReverseBridge(row) {
  const r = row.reverse;
  const d = bridgeDossier(row);
  return `<section class="card perspective-note"><h3>Misreading blocked</h3><p>${esc(r.misreadingBlocked)}</p>
    ${noteSection("Clarification", r.clarification)}</section>
    <section class="card"><h3>Clarified passages</h3>${r.passageIds.map(bridgePassage).join("")}</section>
    <section class="card"><h3>Philological reading verdicts</h3>${d ? `<p>${esc(d.dossierId)} · ${esc(d.title)}</p>
    ${d.readingVerdicts.map(v => {
      const tone = {"Linguistically Admissible": "teal", "Linguistically Constrained": "amber", "Linguistically Ruled Out": "crimson"}[v.status] || "";
      return `<article class="evidence-note"><span class="badge badge-${tone}">${esc(v.status)}</span><h4>${esc(v.readingLabel)}</h4>
        ${v.readingId == null ? "<p>Unlinked explanatory verdict</p>" : `<code>${esc(v.readingId)}</code>`}<p>${esc(v.grammaticalReason)}</p></article>`;
    }).join("")}` : unresolved("passage dossier", row.forward.dossierId)}</section>
    <section class="card"><h3>Theological witness</h3>${witnessCard(r.theologicalWitness, state.bridgeWitnessMap)}</section>
    <section class="card"><h3>Related evidence</h3><div class="chip-group">${row.forward.studies.map(studyLink).join("")}</div>
      ${endpointCards(row.convergence)}</section>`;
}

function studyLink(study) {
  return state.sourceMap.get(study.sourceId)?.kind === "Empirical" ? sourceButton(study.sourceId) : unresolved("empirical study", study.sourceId);
}

function endpointCards(c) {
  return `<div class="evidence-grid">${[["Science", c.scienceConclusionId], ["Practice", c.practiceConclusionId], ["Theology", c.theologyConclusionId]]
    .map(([label, id]) => `<section><h4>${label}</h4>${conclusionCard(id)}</section>`).join("")}</div>`;
}

function renderConvergenceBridge(row) {
  const c = row.convergence;
  const registered = state.conclusionsByDeclaration.get(c.crossStackTheorem);
  return `<ol class="convergence-chain">
    <li class="card"><h3>Foundations Law</h3>${witnessCard(row.forward.foundation, state.bridgeWitnessMap)}</li>
    <li class="card"><h3>Cross-Stack Bridge Theorem</h3>${witnessCard(c.crossStackTheorem, state.bridgeWitnessMap)}
      ${registered ? conclusionCard(registered.id) : ""}</li>
    <li class="card"><h3>Empirical Studies</h3><div class="chip-group">${row.forward.studies.map(studyLink).join("")}</div></li>
    <li class="card"><h3>Registered Kernel Endpoints</h3><p class="muted-note">Curated links. Each inspector lists its verified proof dependencies.</p>
    ${endpointCards(c)}</li></ol>`;
}

function bridgeTabButton(group, value, label, selected, panel, title = label) {
  return `<button type="button" class="chip ${selected ? "active" : ""}" id="bridge-${group}-${esc(value)}" role="tab"
    data-${group}="${esc(value)}" aria-selected="${selected}" aria-controls="${panel}" tabindex="${selected ? 0 : -1}" title="${esc(title)}">${esc(label)}</button>`;
}

function renderBridgeTab() {
  const strip = document.getElementById("bridgeEngineTabs");
  const title = document.getElementById("bridgeEngineTitle");
  const superLink = document.getElementById("bridgeSuperEngineLink");
  const modes = document.getElementById("bridgeModeTabs");
  const result = document.getElementById("bridgeResult");
  const panel = document.getElementById("bridgeEnginePanel");
  panel.removeAttribute("aria-labelledby");
  result.removeAttribute("aria-labelledby");
  modes.replaceChildren();
  result.replaceChildren();
  if (superLink) superLink.innerHTML = "";
  if (!state.data.tenEnginesBidirectionalBridge?.length) {
    strip.replaceChildren();
    title.textContent = "This export has no Scripture <-> Reality engine bridge.";
    return;
  }
  const id = state.bridgeEngine;
  strip.innerHTML = Array.from(state.bridgeByEngineId, ([key, row]) => {
    const mapInfo = BRIDGE_TO_SUPER_ENGINE[key];
    const lbl = mapInfo ? `${key} (${mapInfo.superId})` : key;
    return bridgeTabButton("engine", key, lbl, key === id, panel.id, `${row?.label || key}${mapInfo ? ` | ${mapInfo.label}` : ""}`);
  }).join("");
  if (!state.bridgeByEngineId.has(id)) {
    title.textContent = `Unknown bridge: ${id}`;
    result.textContent = "Choose a bridge above to inspect it.";
    if (strip.firstElementChild) strip.firstElementChild.tabIndex = 0;
    return;
  }
  panel.setAttribute("aria-labelledby", `bridge-engine-${id}`);
  const row = state.bridgeByEngineId.get(id);
  if (!row) {
    title.textContent = `Duplicate bridge ID: ${id}`;
    return;
  }
  const mapInfo = BRIDGE_TO_SUPER_ENGINE[id];
  if (superLink && mapInfo) {
    superLink.innerHTML = `
      <div style="display:flex;align-items:center;gap:0.5rem;flex-wrap:wrap;">
        <span class="badge badge-teal">Super-Engine: ${esc(mapInfo.label)}</span>
        <span class="muted-note" style="font-size:0.8rem;">${esc(mapInfo.note)}</span>
        <button type="button" class="btn btn-ghost btn-xs" data-open-super-engine="${esc(mapInfo.superId)}">Inspect ${esc(mapInfo.superId)} in Tab I -&gt;</button>
      </div>
    `;
  }
  title.textContent = `${id} · ${row.label}`;
  modes.innerHTML = Array.from(bridgeModes, ([mode, label]) => bridgeTabButton("mode", mode, label, mode === state.bridgeMode, result.id)).join("");
  result.setAttribute("aria-labelledby", `bridge-mode-${state.bridgeMode}`);
  const f = row.forward;
  const render = {forward: renderForwardBridge, reverse: renderReverseBridge, convergence: renderConvergenceBridge};
  const complete = row.convergence && row.reverse && f && Array.isArray(f.studies) && Array.isArray(f.otherFoundations) && Array.isArray(row.reverse.passageIds);
  result.innerHTML = (complete ? render[state.bridgeMode](row) : unresolved("bridge record", id)) +
    `<aside class="bridge-boundaries evidence-grid" aria-label="Model assumptions and limits">
      ${noteSection("Bridge Assumption", row.convergence?.bridgeAssumption)}
      ${noteSection("Anti-Eisegesis Boundary", row.antiEisegesisBoundary)}
      ${noteSection("Open Hinge Note", row.openHingeNote)}</aside>`;
}

function renderSourcesTab() {
  document.querySelectorAll("#sourcesSubviewTabs .subtab-btn").forEach((btn) => {
    const active = btn.dataset.subview === state.sourcesSubview;
    btn.classList.toggle("active", active);
    btn.setAttribute("aria-selected", String(active));
  });
  document.querySelectorAll("#panel-sources .subview-panel").forEach((panel) => {
    panel.classList.toggle("active", panel.id === `subview-${state.sourcesSubview}`);
  });

  if (state.sourcesSubview === "tier1") renderTier1Sources();
  if (state.sourcesSubview === "philology") renderPhilologyDossiers();
  if (state.sourcesSubview === "extraction") renderMeaningExtractionDashboard();
}

function boundsTable(bounds) {
  if (!bounds?.length) return "";
  return `<div class="table-wrap"><table class="bounds-mini-table"><thead><tr>
    <th>Metric</th><th>Lower</th><th>Point</th><th>Upper</th><th>Unit</th></tr></thead>
    <tbody>${bounds.map(b => `<tr>${[b.label, b.lower, b.point, b.upper, b.unit].map(v => `<td>${esc(v)}</td>`).join("")}</tr>`).join("")}</tbody></table></div>`;
}

function sourceBody(s, full = false) {
  const p = s.payload || {};
  const script = p.originalText || p.originalExcerpt;
  const excerpt = s.kind === "Historical" && !full && script?.length > 260 ? `${script.slice(0, 260)}...` : script;
  const bounds = p.quantitativeBounds || [];
  return `<div class="source-facts">
    <div class="chip-group">${[p.language, p.testament, p.genre, p.domain, p.dateRange].filter(Boolean).map(t => `<span class="badge">${esc(t)}</span>`).join("")}</div>
    ${excerpt ? `<div class="original-script" dir="${isRtlLanguage(p.language) ? "rtl" : "ltr"}">${esc(excerpt)}</div>` : ""}
    ${p.transliteration ? `<div class="translit">${esc(p.transliteration)}</div>` : ""}
    ${[["Addressee", p.addresseeScope], ["Citation", p.citation], ["Identifier", p.identifier], ["Design", p.studyDesign],
      ["Population / scope", p.sampleOrScope], ["Witness", p.witness], ["Transmission", p.transmissionNotes],
      ["Statement", p.mathematicalStatement], ["Formal role", p.formalRole], ["Contestability", p.contestabilityNote]]
      .filter(([, value]) => value).map(([label, value]) => `<p><strong>${label}</strong> ${esc(value)}</p>`).join("")}
    ${p.keyTerms?.length ? `<div class="keyterm-chips">${p.keyTerms.slice(0, full ? undefined : 6).map(k =>
      `<span class="keyterm-chip" title="${esc(k.morphology)}">${esc(k.headword)} (${esc(k.transliteration)})</span>`).join("")}</div>` : ""}
    ${boundsTable(full ? bounds : bounds.slice(0, 5))}
    ${!full && bounds.length > 5 ? `<p class="muted-note">Showing 5 of ${bounds.length} bounds.</p>` : ""}</div>`;
}

function renderSourcePreview(s) {
  const bound = state.sourceToConclusions.get(s.id) || [];
  const readings = state.sourceToReadings.get(s.id) || [];
  return `<article class="source-card">
    <div class="chip-group"><span class="badge badge-gold">${esc(s.id)}</span><span class="badge">${esc(s.kind)}</span>
      ${readings.length ? `<span class="badge">${readings.length} readings</span>` : ""}</div>
    <h3 class="source-card-title">${esc(s.title)}</h3>${sourceBody(s)}
    ${sourceButton(s.id, "Inspect Full Source")}
    ${bound.length ? `<div class="chip-group">Bound in ${bound.slice(0, 6).map(id => `<button class="btn btn-xs" type="button" data-conclusion-id="${esc(id)}">${esc(id)}</button>`).join("")}
      ${bound.length > 6 ? `<span class="badge">+${bound.length - 6}</span>` : ""}</div>` : ""}</article>`;
}

function openSourceDrawer(sourceId, triggerEl) {
  const s = state.sourceMap.get(sourceId);
  const dialog = document.getElementById("sourceDialog");
  state.sourceTrigger = triggerEl;
  document.getElementById("sourceDialogTitle").textContent = s ? `${s.id} · ${s.title}` : "Source detail";
  const readings = state.sourceToReadings.get(sourceId) || [];
  const conclusions = state.sourceToConclusions.get(sourceId) || [];
  const engines = state.bridgeSources.get(sourceId) || [];
  document.getElementById("sourceDialogBody").innerHTML = !s ? unresolved("source", sourceId) : `
    <span class="badge">${esc(s.kind)}</span> <span class="badge">${esc(s.tier)}</span>${sourceBody(s, true)}
    <h3>Registered readings (${readings.length})</h3>
    ${readings.map(r => `<section class="evidence-note"><code>${esc(r.readingId)}</code><h4>${esc(r.label)}</h4><p>${esc(r.originalBasis)}</p></section>`).join("")}
    <h3>Bound conclusions (${conclusions.length})</h3><div class="evidence-grid">${conclusions.map(conclusionCard).join("")}</div>
    ${engines.length ? `<h3>Curated engine links</h3><div class="chip-group">${engines.map(bridgeButton).join("")}</div>` : ""}
    <details class="audit-witness"><summary>Complete source record</summary><pre>${esc(JSON.stringify(s, null, 2))}</pre></details>
    <button type="button" class="btn btn-gold" data-sources-route="${esc(sourceId)}">Open in Sources Tab</button>`;
  if (!dialog.open) dialog.showModal();
  document.getElementById("closeSourceDialog").focus();
}

function closeSourceDrawer() {
  const dialog = document.getElementById("sourceDialog");
  if (!dialog?.open) return;
  dialog.close();
  if (state.sourceTrigger?.isConnected) state.sourceTrigger.focus();
  state.sourceTrigger = null;
}

function renderTier1Sources() {
  const q = state.srcSearch.trim().toLowerCase();
  const list = (state.data.sources || []).filter((s) => {
    if (state.srcKind !== "all" && s.kind !== state.srcKind) return false;
    if (state.srcBoundOnly && !(state.sourceToConclusions.get(s.id)?.length)) return false;
    if (q) {
      const p = s.payload || {};
      const kt = Array.isArray(p.keyTerms) ? p.keyTerms.map((k) => `${k.headword} ${k.transliteration}`).join(" ") : "";
      const hay = `${s.id} ${s.title} ${p.bookName || ""} ${p.passage || ""} ${p.originalText || ""} ${p.originalExcerpt || ""} ${p.transliteration || ""} ${p.citation || ""} ${p.witness || ""} ${p.domain || ""} ${kt}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  const countEl = document.getElementById("srcResultCount");
  if (countEl) countEl.textContent = `Showing ${formatNum(list.length)} of ${formatNum(state.data.sources.length)} sources`;

  const perPage = 36;
  const totalPages = Math.max(1, Math.ceil(list.length / perPage));
  if (state.srcPage > totalPages) state.srcPage = 1;
  const pageItems = list.slice((state.srcPage - 1) * perPage, state.srcPage * perPage);

  const container = document.getElementById("sourcesList");
  if (!pageItems.length) {
    container.innerHTML = `<div class="card"><p>No sources match the active filter${q ? `: ${esc(state.srcSearch)}` : ""}.</p></div>`;
  } else {
    container.innerHTML = pageItems.map(renderSourcePreview).join("");
  }

  renderPagination("sourcesPagination", state.srcPage, totalPages, (next) => {
    state.srcPage = next;
    renderTier1Sources();
    document.getElementById("subview-tier1")?.scrollIntoView({ behavior: "smooth", block: "start" });
  });
}

function renderPhilologyDossiers() {
  const st = state.data.stats;
  const summaryStrip = document.getElementById("philSummaryStrip");
  if (summaryStrip) {
    summaryStrip.innerHTML = `
      <span class="badge badge-gold">${formatNum(st.philologyDossiers)} Total Dossiers</span>
      <span class="badge badge-crimson">${formatNum(st.philologyRuledOut)} Linguistically Ruled Out</span>
      <span class="badge badge-amber">${formatNum(st.philologyConstrained)} Linguistically Constrained</span>
      <span class="badge badge-teal">${formatNum(st.philologyAdmissible)} Linguistically Admissible</span>
    `;
  }

  const q = state.philSearch.trim().toLowerCase();
  const list = (state.data.philology || []).filter((d) => {
    if (state.philLang !== "all" && d.language !== state.philLang) return false;
    if (state.philVerdict !== "all") {
      const hasStatus = (d.readingVerdicts || []).some((rv) => rv.status === state.philVerdict);
      if (!hasStatus) return false;
    }
    if (q) {
      const rvText = (d.readingVerdicts || []).map((rv) => `${rv.readingId || ""} ${rv.readingLabel} ${rv.grammaticalReason}`).join(" ");
      const hay = `${d.dossierId} ${d.hingeOrDomain} ${d.title} ${d.originalPhrase} ${d.transliteration} ${d.morphologicalAndSyntacticAnalysis} ${d.secondTempleAndManuscriptEvidence} ${d.formalWitnessTheorem} ${rvText}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  const countEl = document.getElementById("philResultCount");
  if (countEl) countEl.textContent = `Showing ${list.length} of ${state.data.philology.length} dossiers`;

  const container = document.getElementById("philologyList");
  if (!list.length) {
    container.innerHTML = `<div class="card"><p style="margin:0;color:var(--text-muted);">No philology dossiers match the active filters.</p></div>`;
    return;
  }

  container.innerHTML = list.map((d) => {
    const rtl = isRtlLanguage(d.language);
    const modPath = moduleToPath(d.witnessModuleName);
    return `
      <article class="phil-card">
        <div style="display:flex;justify-content:space-between;align-items:center;gap:0.4rem;flex-wrap:wrap;">
          <div style="display:flex;gap:0.35rem;flex-wrap:wrap;">
            <span class="badge badge-gold badge-mono">${esc(d.dossierId)}</span>
            <span class="badge badge-violet">${esc(d.language)}</span>
            <span class="badge ${axiomBadgeClass(d.witnessAxiomProfile)}">${esc(d.witnessAxiomProfile)}</span>
          </div>
          <span class="badge">${esc(d.hingeOrDomain)}</span>
        </div>

        <h3 style="margin:0;font-family:var(--font-serif);font-size:1.12rem;">${esc(d.title)}</h3>

        <div style="padding:0.65rem 0.85rem;background:var(--bg-inset);border:1px solid var(--border);border-radius:var(--radius-sm);">
          <div class="original-script" dir="${rtl ? "rtl" : "ltr"}" style="margin:0;">${esc(d.originalPhrase)}</div>
          <div class="translit" style="margin:0.2rem 0 0;">${esc(d.transliteration)}</div>
        </div>

        <div style="font-size:0.83rem;color:var(--text-muted);">
          <strong style="color:var(--text);">Morphological &amp; Syntactic Analysis:</strong> ${esc(d.morphologicalAndSyntacticAnalysis)}
        </div>
        <div style="font-size:0.82rem;color:var(--text-muted);">
          <strong style="color:var(--text);">Second-Temple &amp; Manuscript Evidence:</strong> ${esc(d.secondTempleAndManuscriptEvidence)}
        </div>

        <div>
          <div style="font-size:0.75rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);font-weight:700;margin-bottom:0.35rem;">
            Reading Verdicts (${(d.readingVerdicts || []).length})
          </div>
          ${(d.readingVerdicts || []).map((rv) => {
            const cls = rv.status === "Linguistically Ruled Out"
              ? "ruled-out"
              : rv.status === "Linguistically Constrained" || rv.status === "Unreviewed / Not Assessed"
                ? "constrained"
                : "admissible";
            const bdg = rv.status === "Linguistically Ruled Out"
              ? "badge-crimson"
              : rv.status === "Linguistically Constrained"
                ? "badge-amber"
                : rv.status === "Unreviewed / Not Assessed"
                  ? "badge-violet"
                  : "badge-teal";
            return `
              <div class="phil-verdict-row ${cls}">
                <div style="display:flex;justify-content:space-between;gap:0.4rem;flex-wrap:wrap;margin-bottom:0.2rem;">
                  <strong>${esc(rv.readingLabel)}</strong>
                  <span class="badge ${bdg}">${esc(rv.status)}</span>
                </div>
                ${rv.readingId ? `<div style="margin-bottom:0.2rem;"><code>${esc(rv.readingId)}</code></div>` : ""}
                <div style="color:var(--text-muted);">${esc(rv.grammaticalReason)}</div>
              </div>
            `;
          }).join("")}
        </div>

        <div class="boundary-box" style="font-size:0.81rem;">
          <strong>Friction Resolution:</strong> ${esc(d.frictionResolutionSummary)}
        </div>

        <details style="font-size:0.8rem;">
          <summary style="cursor:pointer;color:var(--gold);font-weight:600;">
            Verified Lean Witness: <code>${esc(d.formalWitnessTheorem)}</code>
          </summary>
          <div style="margin-top:0.45rem;">
            <div style="margin-bottom:0.35rem;">
              Module: <a href="${REPO_GITHUB_BLOB}${esc(modPath)}" target="_blank" rel="noopener noreferrer"><code>${esc(modPath)}</code></a>
            </div>
            <pre class="lean-sig-box">${esc(d.witnessTypeSignature)}</pre>
          </div>
        </details>
      </article>
    `;
  }).join("");
}

function renderMeaningExtractionDashboard() {
  const me = state.data?.meaningExtraction;
  const dash = document.getElementById("extractionDashboard");
  if (!me || !dash) return;

  const pct = (a, b) => (b > 0 ? Math.min(100, Math.round((a / b) * 100)) : 0);

  dash.innerHTML = `
    <div class="kpi-grid">
      <div class="kpi-card kpi-highlight">
        <div class="kpi-num">${me.scriptureCommentaryLeakSources} / ${me.readingCommentaryLeakCount}</div>
        <div class="kpi-label">Commentary Leak Audit</div>
        <div class="kpi-sub">Zero scripture source leaks and zero reading commentary leaks</div>
      </div>
      <div class="kpi-card kpi-highlight">
        <div class="kpi-num">${formatNum(me.scriptureWithOriginalScript)} / ${formatNum(me.scriptureCount)}</div>
        <div class="kpi-label">Original-Script Coverage</div>
        <div class="kpi-sub">100% of Scripture entries carry Hebrew, Aramaic, or Koine Greek</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-num">${formatNum(me.treebankTotalTokens)}</div>
        <div class="kpi-label">Canonical Treebank Tokens</div>
        <div class="kpi-sub">${me.treebankTotalBooks} books, ${formatNum(me.treebankTotalVerses)} verses (${formatNum(me.treebankDdfDistinctVersesCovered)} covered)</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-num">${formatNum(me.totalKeyTerms)}</div>
        <div class="kpi-label">Lexical Key Terms</div>
        <div class="kpi-sub">${formatNum(me.totalAttestedGlosses)} attested glosses (${formatNum(me.totalPolysemousTerms)} polysemous)</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-num">${me.endToEndLanguageToMathChains}</div>
        <div class="kpi-label">End-to-End Language-to-Math Chains</div>
        <div class="kpi-sub">${me.existingPremiseFamiliesAudited} premise families audited forward</div>
      </div>
      <div class="kpi-card">
        <div class="kpi-num">${me.trackedTextualTraditionDivergences}</div>
        <div class="kpi-label">Textual Tradition Divergences</div>
        <div class="kpi-sub">${me.canonicalBooksInTemporalAST} canonical books in Temporal AST</div>
      </div>
    </div>

    <div class="audit-two-col">
      <div class="card">
        <div class="card-header compact">
          <div>
            <h3>32-Passage Benchmark &amp; Forward Synthesis</h3>
            <p class="card-sub">Classification of textual passages and forward-synthesized formal outcomes without commentary smuggling.</p>
          </div>
        </div>
        ${renderAuditBar("Scope Bridge Required", me.benchmarkScopeBridgeRequired, me.benchmarkTotal, "gold")}
        ${renderAuditBar("Discourse Blocked", me.benchmarkDiscourseBlocked, me.benchmarkTotal, "amber")}
        ${renderAuditBar("Variant Sensitive", me.benchmarkVariantSensitive, me.benchmarkTotal, "violet")}
        ${renderAuditBar("Direct Universal", me.benchmarkDirectUniversal, me.benchmarkTotal, "teal")}

        <h4 style="margin:1.1rem 0 0.55rem;font-size:0.78rem;text-transform:uppercase;letter-spacing:0.08em;color:var(--gold);">Forward-Synthesized Formal Outcomes</h4>
        <div style="display:flex;gap:0.45rem;flex-wrap:wrap;">
          <span class="badge badge-teal">Forced True: ${me.forwardSynthesizedForcedTrue}</span>
          <span class="badge badge-crimson">Forced False: ${me.forwardSynthesizedForcedFalse}</span>
          <span class="badge badge-amber">Open Hinges: ${me.forwardSynthesizedOpenHinges}</span>
          <span class="badge">Unconstrained: ${me.forwardSynthesizedUnconstrained}</span>
        </div>
      </div>

      <div class="card">
        <div class="card-header compact">
          <div>
            <h3>Scripture Scope Discipline &amp; Blind Corpus Mining</h3>
            <p class="card-sub">Tracking explicit scope bridges, variant sensitivity, and unsupervised corpus channels.</p>
          </div>
        </div>
        ${renderAuditBar("Explicit Bridge Required (Scripture)", me.scriptureRequiringExplicitBridge, me.scriptureCount, "gold")}
        ${renderAuditBar("Variant-Sensitive Passages", me.scriptureVariantSensitive, me.scriptureCount, "violet")}
        ${renderAuditBar("Treebank Resolved Anchors", me.treebankDdfResolvedAnchors, me.scriptureCount, "teal")}
        ${renderAuditBar("Unsupervised Corpus Audit Channels", me.corpusAuditUnsupervisedChannels, me.corpusAuditChannelsTotal, "teal")}

        <div style="margin-top:0.9rem;padding:0.65rem 0.85rem;border-radius:var(--radius-sm);background:var(--bg-inset);border:1px solid var(--border);font-size:0.82rem;color:var(--text-muted);">
          <strong>Blind Corpus Mining Audit:</strong> ${me.corpusAuditChannelsTotal} total channels (${me.corpusAuditUnsupervisedChannels} unsupervised, ${me.corpusAuditTargetedChannels} targeted);
          ${me.blindMinedCandidatesAudited} blind-mined candidates audited -&gt; <strong style="color:var(--teal);">${me.blindMinedVerifiedNewPremises}</strong> verified new premise promoted;
          ${me.treebankDdfVariantOmittedAnchors} variant-omitted anchor explicitly tracked; ${pct(me.scriptureDirectStrictCandidate, me.scriptureCount)}% (${me.scriptureDirectStrictCandidate}/${me.scriptureCount}) direct strict candidate.
        </div>
      </div>
    </div>
  `;

  // Optional data.lxxQumranAudit panel
  const lxxSlot = document.getElementById("lxxQumranAuditSlot");
  if (!lxxSlot) return;
  if (state.data.lxxQumranAudit) {
    const lxx = state.data.lxxQumranAudit;
    const cov = lxx.coverage || null;
    const entries = Array.isArray(lxx) ? lxx : (lxx.divergences || lxx.entries || lxx.rows || []);
    const lemmaCount = Array.isArray(lxx.lemmaBridges) ? lxx.lemmaBridges.length : 0;
    lxxSlot.innerHTML = `
      <div class="card" style="border-color:var(--teal-border);">
        <div class="card-header compact">
          <div>
            <span class="kicker">Compiled Textual Tradition Audit</span>
            <h3>Rahlfs LXX &amp; Qumran Textual Divergence Audit</h3>
            <p class="card-sub">Automatically rendered from compiled <code>conclusions.json</code> (<code>lxxQumranAudit</code>).</p>
          </div>
          <div style="display:flex;gap:0.35rem;flex-wrap:wrap;">
            ${cov ? `<span class="badge badge-gold">${formatNum(cov.protocanonicalBookCount)} Protocanonical OT Books</span>` : ""}
            ${cov ? `<span class="badge">${formatNum(cov.totalRahlfsDatasetTokens)} Rahlfs Tokens</span>` : ""}
            ${lemmaCount ? `<span class="badge badge-violet">${formatNum(lemmaCount)} Greek Lemma Bridges</span>` : ""}
            <span class="badge badge-teal">${Array.isArray(entries) ? `${entries.length} Verified Divergences` : "Present"}</span>
          </div>
        </div>
        ${Array.isArray(entries) && entries.length && typeof entries[0] === "object" && entries[0].divergenceId ? `
          <div class="table-wrap">
            <table class="data-table">
              <thead>
                <tr><th>ID</th><th>MT Ref</th><th>LXX Ref</th><th>NT Ref</th><th>Shared LXX-NT Lemmas</th><th>Qumran / Manuscript Witness Note</th></tr>
              </thead>
              <tbody>
                ${entries.map((row) => `
                  <tr>
                    <td><code>${esc(row.divergenceId)}</code></td>
                    <td style="font-size:0.8rem;">${esc(row.mtRef)}</td>
                    <td style="font-size:0.8rem;">${esc(row.lxxRef)}</td>
                    <td style="font-size:0.8rem;">${esc(row.ntRef)}</td>
                    <td class="badge-mono">${esc(row.sharedLxxNtLemmaCount)}</td>
                    <td style="font-size:0.79rem;color:var(--text-muted);">${esc(row.qumranOrManuscriptWitnessNote)}</td>
                  </tr>
                `).join("")}
              </tbody>
            </table>
          </div>
        ` : `<pre class="lean-sig-box">${esc(JSON.stringify(lxx, null, 2))}</pre>`}
      </div>
    `;
  } else {
    lxxSlot.innerHTML = `
      <div class="card">
        <div class="card-header compact">
          <div>
            <span class="kicker">LXX &amp; Qumran Tradition Tracking</span>
            <h3>Tracked Textual Tradition Divergences</h3>
            <p class="card-sub">Currently ${me.trackedTextualTraditionDivergences} textual tradition divergences are tracked in <code>meaningExtraction</code> (and ${(state.data?.philology || []).length} original-language philology dossiers are browsable in the Philology Dossiers subview). If a future kernel build exports <code>data.lxxQumranAudit</code> inside <code>conclusions.json</code>, this dashboard automatically renders its full divergence table here.</p>
          </div>
        </div>
      </div>
    `;
  }
}

function renderAuditBar(label, value, total, colorClass) {
  const pct = total > 0 ? Math.min(100, Math.round((value / total) * 100)) : 0;
  return `
    <div class="bar-row">
      <div class="bar-row-head">
        <span>${esc(label)}</span>
        <span class="badge-mono"><strong>${formatNum(value)}</strong> / ${formatNum(total)} (${pct}%)</span>
      </div>
      <div class="bar-track"><div class="bar-fill ${colorClass}" style="width:${pct}%"></div></div>
    </div>
  `;
}

// ============================================================================
// 14. SHARED PAGINATION HELPER
// ============================================================================

function renderPagination(containerId, currentPage, totalPages, onPage) {
  const el = document.getElementById(containerId);
  if (!el) return;
  if (totalPages <= 1) {
    el.innerHTML = "";
    return;
  }
  el.innerHTML = `
    <button type="button" class="btn btn-ghost btn-xs" ${currentPage <= 1 ? "disabled" : ""} data-pg="${currentPage - 1}">&lt;- Prev</button>
    <span class="badge badge-mono">Page ${currentPage} of ${totalPages}</span>
    <button type="button" class="btn btn-ghost btn-xs" ${currentPage >= totalPages ? "disabled" : ""} data-pg="${currentPage + 1}">Next -&gt;</button>
  `;
  el.querySelectorAll("[data-pg]").forEach((btn) => {
    btn.addEventListener("click", () => {
      const p = Number(btn.dataset.pg);
      if (p >= 1 && p <= totalPages) onPage(p);
    });
  });
}

// ============================================================================
// 15. DATA LOADING (AUTO-FETCH + QUERY OVERRIDE + OFFLINE FILE / DROP)
// ============================================================================

function showAppWithData(jsonObj) {
  indexKernelData(jsonObj);
  document.getElementById("loadingBanner")?.classList.add("hidden");
  document.getElementById("offlineBanner")?.classList.add("hidden");
  document.getElementById("appContent")?.classList.remove("hidden");
  renderHeaderTelemetry();
  handleHashNavigation();
}

function showOfflineBanner(detailText) {
  document.getElementById("loadingBanner")?.classList.add("hidden");
  document.getElementById("appContent")?.classList.add("hidden");
  const banner = document.getElementById("offlineBanner");
  banner?.classList.remove("hidden");
  const det = document.getElementById("offlineErrorDetail");
  if (det && detailText) det.textContent = detailText;
}

let loadSequence = 0;

function handleLocalJsonFile(file) {
  if (!file) return;
  const loadId = ++loadSequence;
  document.getElementById("offlineBanner")?.classList.add("hidden");
  document.getElementById("loadingBanner")?.classList.remove("hidden");
  const st = document.getElementById("loadingStatusText");
  if (st) st.textContent = `Parsing local file ${file.name} (${(file.size / (1024 * 1024)).toFixed(2)} MB)...`;

  const reader = new FileReader();
  reader.onload = () => {
    if (loadId !== loadSequence) return;
    try {
      const parsed = JSON.parse(String(reader.result));
      if (!parsed || !Array.isArray(parsed.conclusions)) {
        throw new Error("Selected JSON does not appear to be a valid DDF kernel conclusions.json payload.");
      }
      showAppWithData(parsed);
    } catch (err) {
      showOfflineBanner(`Failed to parse ${file.name}: ${err.message}`);
    }
  };
  reader.onerror = () => {
    if (loadId === loadSequence) showOfflineBanner(`Could not read local file ${file.name}.`);
  };
  reader.readAsText(file, "utf-8");
}

async function bootLoadKernel() {
  const loadId = ++loadSequence;
  const params = new URLSearchParams(window.location.search);
  if (location.protocol === "file:" && !params.has("data")) {
    showOfflineBanner("Choose the local kernel JSON or drop it below to load the explorer.");
    return;
  }
  const dataUrl = params.get("data") || "../kernel/conclusions.json";
  const st = document.getElementById("loadingStatusText");
  if (st) st.innerHTML = `Fetching <code>${esc(dataUrl)}</code> and indexing proof DAG, primary sources, and philology dossiers...`;

  try {
    const resp = await fetch(dataUrl, { cache: "no-store" });
    if (!resp.ok) {
      throw new Error(`HTTP ${resp.status} while fetching ${dataUrl}`);
    }
    const parsed = await resp.json();
    if (loadId === loadSequence) showAppWithData(parsed);
  } catch (err) {
    if (loadId === loadSequence) showOfflineBanner(`Could not automatically fetch ${dataUrl} (${err.message}). Select kernel/conclusions.json directly below.`);
  }
}

// ============================================================================
// 16. GLOBAL EVENT WIRING & THEME MANAGEMENT
// ============================================================================

function initTheme() {
  let saved = "dark";
  try { saved = localStorage.getItem("ddf_explorer_theme") || saved; } catch { /* Storage may be unavailable offline. */ }
  applyTheme(saved);
  document.getElementById("themeToggleBtn")?.addEventListener("click", () => {
    const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
    applyTheme(next);
    try { localStorage.setItem("ddf_explorer_theme", next); } catch { /* Keep the session theme. */ }
  });
}

function applyTheme(theme) {
  document.documentElement.dataset.theme = theme === "light" ? "light" : "dark";
  const lbl = document.getElementById("themeToggleLabel");
  if (lbl) lbl.textContent = theme === "light" ? "Obsidian" : "Parchment";
}

function wireEvidenceControls() {
  const dialog = document.getElementById("sourceDialog");
  document.getElementById("closeSourceDialog").addEventListener("click", closeSourceDrawer);
  dialog.addEventListener("cancel", event => { event.preventDefault(); closeSourceDrawer(); });
  dialog.addEventListener("click", event => {
    if (event.target !== dialog) return;
    const r = dialog.getBoundingClientRect();
    if (event.clientX < r.left || event.clientX > r.right || event.clientY < r.top || event.clientY > r.bottom) closeSourceDrawer();
  });
  document.getElementById("openTraditions")?.addEventListener("click", () => {
    setActiveTab("traditions");
    document.getElementById("tab-traditions").focus();
  });
  const traditionFilters = document.getElementById("traditionFilters");
  document.getElementById("traditionSearch").addEventListener("input", e => {
    clearTraditionSelection();
    state.traditionQuery = e.target.value;
    renderTraditionsTab();
  });
  traditionFilters.addEventListener("click", event => {
    const b = event.target.closest("[data-era], [data-verdict]");
    if (!b) return;
    clearTraditionSelection();
    if (b.dataset.era) state.traditionEra = b.dataset.era;
    if (b.dataset.verdict) state.traditionVerdict = b.dataset.verdict;
    renderTraditionsTab();
    refocusControl(traditionFilters, b);
  });
  document.addEventListener("click", event => {
    const b = event.target.closest("button");
    if (!b) return;
    const {sourceDetail, sourcesRoute, conclusionId, bridgeEngine, traditionId, mode, engine, openSuperEngine} = b.dataset;
    if (sourceDetail) openSourceDrawer(sourceDetail, b);
    else if (openSuperEngine) {
      state.selectedEngineId = openSuperEngine;
      navigate("engines", openSuperEngine);
      document.getElementById("engineDetailDrawer")?.scrollIntoView({ behavior: "smooth", block: "nearest" });
    } else if (sourcesRoute) {
      navigate("sources", sourcesRoute);
      document.getElementById("srcSearchInput").focus();
    } else if (conclusionId && state.conclusionMap.has(conclusionId)) openConclusionInTab(conclusionId);
    else if (bridgeEngine || engine || mode) {
      navigate("bridge", bridgeEngine || engine || state.bridgeEngine, bridgeEngine ? "forward" : mode || state.bridgeMode);
      const selected = mode ? "bridgeModeTabs" : "bridgeEngineTabs";
      document.querySelector(`#${selected} [tabindex="0"]`)?.focus();
    } else if (traditionId) {
      if (state.traditionId === traditionId) navigate("traditions");
      else navigate("traditions", traditionId);
      refocusControl(document.getElementById("traditionTimeline"), b);
    }
  });
  document.addEventListener("keydown", event => {
    const tab = event.target.closest(".tab-btn, #bridgeEngineTabs [role=tab], #bridgeModeTabs [role=tab]");
    if (!tab) return;
    const keys = ["ArrowLeft", "ArrowRight", "Home", "End"];
    if (!keys.includes(event.key)) return;
    event.preventDefault();
    const tabs = [...tab.closest("[role=tablist]").querySelectorAll("[role=tab]")];
    const index = tabs.indexOf(tab);
    const next = event.key === "Home" ? 0 : event.key === "End" ? tabs.length - 1
      : (index + (event.key === "ArrowRight" ? 1 : -1) + tabs.length) % tabs.length;
    tabs[next].focus();
    tabs[next].click();
  });
}

function clearTraditionSelection() {
  if (state.traditionId) {
    state.traditionId = null;
    history.replaceState(null, "", "#traditions");
  }
}

function refocusControl(root, previous) {
  if (previous.isConnected) return;
  const attribute = previous.getAttributeNames().find(k => k.startsWith("data-"));
  if (!attribute) return;
  const match = [...root.querySelectorAll(`[${attribute}]`)].find(b => b.getAttribute(attribute) === previous.getAttribute(attribute));
  match?.focus({preventScroll: true});
}

function wireGlobalControls() {
  wireEvidenceControls();
  // Top-level tabs
  document.querySelectorAll(".tab-btn").forEach((btn) => {
    btn.addEventListener("click", () => setActiveTab(btn.dataset.tab));
  });
  window.addEventListener("hashchange", () => {
    if (state.data) handleHashNavigation();
  });

  // File pickers & drag-and-drop
  document.getElementById("chooseHeaderJson").addEventListener("click", () => document.getElementById("headerJsonInput").click());
  ["headerJsonInput", "offlineJsonInput"].forEach((id) => {
    document.getElementById(id)?.addEventListener("change", (ev) => {
      const f = ev.target.files?.[0];
      if (f) handleLocalJsonFile(f);
      ev.target.value = "";
    });
  });

  const dz = document.getElementById("dropZone");
  if (dz) {
    dz.addEventListener("dragover", (ev) => {
      ev.preventDefault();
      dz.classList.add("drag-over");
    });
    dz.addEventListener("dragleave", () => dz.classList.remove("drag-over"));
    dz.addEventListener("drop", (ev) => {
      ev.preventDefault();
      dz.classList.remove("drag-over");
      const f = ev.dataTransfer?.files?.[0];
      if (f) handleLocalJsonFile(f);
    });
    dz.addEventListener("click", (ev) => {
      if (!ev.target.closest("label, input")) {
        document.getElementById("offlineJsonInput")?.click();
      }
    });
    dz.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        document.getElementById("offlineJsonInput")?.click();
      }
    });
  }

  // Quick search button & keyboard `/` shortcut
  const focusSearch = () => {
    if (!state.data) return;
    if (state.activeTab === "traditions" && state.data.christianTraditionsHistoricalMatrix) {
      document.getElementById("traditionSearch").focus();
      return;
    }
    if (state.activeTab === "sources") {
      const target = state.sourcesSubview === "philology"
        ? document.getElementById("philSearchInput")
        : document.getElementById("srcSearchInput");
      if (target) { target.focus(); target.select(); return; }
    }
    setActiveTab("conclusions");
    const inp = document.getElementById("concSearchInput");
    if (inp) { inp.focus(); inp.select(); }
  };

  document.getElementById("quickSearchBtn")?.addEventListener("click", focusSearch);

  document.addEventListener("keydown", (ev) => {
    if (document.getElementById("sourceDialog").open) return;
    if (ev.key === "Escape") {
      closeInspectorModal();
      return;
    }
    const tag = document.activeElement?.tagName;
    if (ev.key === "/" && tag !== "INPUT" && tag !== "TEXTAREA" && tag !== "SELECT") {
      ev.preventDefault();
      focusSearch();
    }
  });

  // Tab 1 controls
  document.querySelectorAll("#engineClusterFilters .chip").forEach((chip) => {
    chip.addEventListener("click", () => {
      state.engineCluster = chip.dataset.cluster;
      document.querySelectorAll("#engineClusterFilters .chip").forEach((c) => c.classList.toggle("active", c === chip));
      renderEnginesTab();
    });
  });

  document.getElementById("toggleEngineMapBtn")?.addEventListener("click", (ev) => {
    state.showEngineInterlock = !state.showEngineInterlock;
    ev.currentTarget.textContent = state.showEngineInterlock ? "Hide Interlock Graph" : "Show Interlock Graph";
    renderEnginesTab();
  });

  // Tab 2 controls
  document.getElementById("resetBaselineBtn")?.addEventListener("click", () => {
    state.simProfile = makeBaselineProfile();
    state.activePresetId = "baselineRestorativeDDF";
    renderSimulatorTab();
  });

  document.getElementById("sweepAllHostileBtn")?.addEventListener("click", () => {
    state.sweepHostileBits = [true, true, true, true, true];
    renderMultiHingeSweep();
  });

  document.getElementById("sweepSyncSimBtn")?.addEventListener("click", () => {
    const live = evaluateProfileExact(state.simProfile, state.sourceMap);
    const byAxis = new Map(live.map((v) => [v.axis, v.status]));
    const h2Status = byAxis.get("Hinge 2");
    state.sweepHostileBits = [
      byAxis.get("Hinge 1") !== "SourceKeepsPledge",
      h2Status !== "ForecastMissing" && h2Status !== "MortalMarginPreserved" && h2Status !== "ResolutionOffsetsCost",
      byAxis.get("Hinge 3") !== "CreatorFavored",
      byAxis.get("Hinge 4") !== "AlmostSureReconciliation",
      byAxis.get("Hinge 5") !== "SymbolicReserveInterval"
    ];
    renderMultiHingeSweep();
  });

  document.getElementById("sweepPenaltyMode")?.addEventListener("change", (ev) => {
    state.sweepPenaltyMode = ev.target.value;
    renderMultiHingeSweep();
  });

  // Tab 3 controls
  document.getElementById("concSearchInput")?.addEventListener("input", (ev) => {
    state.concSearch = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concDomainFilter")?.addEventListener("change", (ev) => {
    state.concDomain = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concRoleFilter")?.addEventListener("change", (ev) => {
    state.concRole = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concProvenanceFilter")?.addEventListener("change", (ev) => {
    state.concProvenance = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concAxiomFilter")?.addEventListener("change", (ev) => {
    state.concAxiom = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concEngineFilter")?.addEventListener("change", (ev) => {
    state.concEngine = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concSortSelect")?.addEventListener("change", (ev) => {
    state.concSort = ev.target.value;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concLiveFlipsToggle")?.addEventListener("change", (ev) => {
    state.concLiveFlipsOnly = ev.target.checked;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concHasDepsToggle")?.addEventListener("change", (ev) => {
    state.concHasDepsOnly = ev.target.checked;
    state.concPage = 1;
    renderConclusionsTab();
  });
  document.getElementById("concResetFiltersBtn")?.addEventListener("click", () => {
    state.concSearch = "";
    state.concDomain = "all";
    state.concRole = "all";
    state.concProvenance = "all";
    state.concAxiom = "all";
    state.concEngine = "all";
    state.concSort = "id";
    state.concLiveFlipsOnly = false;
    state.concHasDepsOnly = false;
    state.concPage = 1;
    document.getElementById("concSearchInput").value = "";
    document.getElementById("concDomainFilter").value = "all";
    document.getElementById("concRoleFilter").value = "all";
    const provSel = document.getElementById("concProvenanceFilter");
    if (provSel) provSel.value = "all";
    document.getElementById("concAxiomFilter").value = "all";
    document.getElementById("concEngineFilter").value = "all";
    document.getElementById("concSortSelect").value = "id";
    document.getElementById("concLiveFlipsToggle").checked = false;
    document.getElementById("concHasDepsToggle").checked = false;
    renderConclusionsTab();
  });

  // Modal close
  document.getElementById("closeModalBtn")?.addEventListener("click", closeInspectorModal);
  document.getElementById("inspectorModal").addEventListener("cancel", ev => { ev.preventDefault(); closeInspectorModal(); });
  document.getElementById("inspectorModal")?.addEventListener("click", (ev) => {
    if (ev.target.id === "inspectorModal") closeInspectorModal();
  });

  // Tab 4 controls
  document.querySelectorAll("#bridgeDirectionFilter .chip").forEach((chip) => {
    chip.addEventListener("click", () => {
      state.bridgeDirection = chip.dataset.bdir;
      document.querySelectorAll("#bridgeDirectionFilter .chip").forEach((c) => c.classList.toggle("active", c === chip));
      renderOneRealityBridgeCatalog();
    });
  });

  // Tab 5 controls
  document.querySelectorAll("#sourcesSubviewTabs .subtab-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      navigate("sources", btn.dataset.subview);
    });
  });

  document.getElementById("srcSearchInput")?.addEventListener("input", (ev) => {
    state.srcSearch = ev.target.value;
    state.srcPage = 1;
    renderTier1Sources();
  });

  document.querySelectorAll("#srcKindFilters .chip").forEach((chip) => {
    chip.addEventListener("click", () => {
      state.srcKind = chip.dataset.kind;
      state.srcPage = 1;
      document.querySelectorAll("#srcKindFilters .chip").forEach((c) => c.classList.toggle("active", c === chip));
      renderTier1Sources();
    });
  });

  document.getElementById("srcBoundOnlyToggle")?.addEventListener("change", (ev) => {
    state.srcBoundOnly = ev.target.checked;
    state.srcPage = 1;
    renderTier1Sources();
  });

  document.getElementById("philSearchInput")?.addEventListener("input", (ev) => {
    state.philSearch = ev.target.value;
    renderPhilologyDossiers();
  });

  document.getElementById("philLangFilter")?.addEventListener("change", (ev) => {
    state.philLang = ev.target.value;
    renderPhilologyDossiers();
  });

  document.getElementById("philVerdictFilter")?.addEventListener("change", (ev) => {
    state.philVerdict = ev.target.value;
    renderPhilologyDossiers();
  });
}

// ============================================================================
// 17. BOOTSTRAP (Browser only; allows Node.js import for parity tests)
// ============================================================================

if (typeof document !== "undefined") {
  const startExplorer = () => {
    initTheme();
    wireGlobalControls();
    bootLoadKernel();
  };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", startExplorer, {once: true});
  else startExplorer();
} else if (typeof process !== "undefined" && process.argv[2] === "--refresh-offline") {
  // Keep the downloadable HTML usable under file URL restrictions with the identical ES module.
  const {pathToFileURL} = await import("node:url");
  if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
    const {readFile, writeFile} = await import("node:fs/promises");
    const {gzipSync} = await import("node:zlib");
    const page = new URL("./index.html", import.meta.url);
    const html = await readFile(page, "utf8");
    const bytes = gzipSync(await readFile(new URL(import.meta.url)), {level: 9});
    const tag = /(<script type="application\/octet-stream" id="offlineModule">)[^<]*(<\/script>)/;
    if (!tag.test(html)) throw new Error("Missing offline module slot in index.html.");
    await writeFile(page, html.replace(tag, (_, start, end) => start + bytes.toString("base64") + end));
  }
}
