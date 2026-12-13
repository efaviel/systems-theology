import DDF.Kernel.ConclusionSchema
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.InformationAndCoding
import DDF.Foundations.ModalAndOntology
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.GroundAndContingency
import DDF.Reality.LayeredCategories
import DDF.Reality.TimeCausationAndPersistence
import DDF.Theology.ClassicalAttributesCoherence
import DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy
import DDF.Physics.InformationThermodynamicsAndLife
import DDF.Physics.NoetherSymmetryAndConservation
import DDF.Physics.PhysicalLawContingencyAndFineTuning
import DDF.Physics.QuantumDecoherenceAndMeasurement
import DDF.Physics.QuantumEntanglementAndBellInequality
import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
import DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel
import DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge
import DDF.Biology.BioethicsEmbodiedVulnerabilityAndCare
import DDF.Biology.DevelopmentalMorphogenesisAndCanalization
import DDF.Biology.EcosystemTrophicNetworksAndResilience
import DDF.Biology.EvolutionaryPopulationGenetics
import DDF.Biology.SymbiosisMutualismAndParasitism

/-!
# Foundations and science

A reading listed under `flipsUnderReadings` changes a premise, excludes a
witness, or changes the criterion used to apply the result.
-/

namespace DDF.Kernel

def foundationsAndScienceConclusions : List ConclusionEntry :=
  /- Ontology and ground -/
  [ { id := "K.ONT.001"
      domain := .ontologyAndGround
      title := "A contingent entity has a sustaining path from a ground"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.GroundAndContingency.contingent_reaches_ground
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds :=
              ["R.PREM.ONT.WELLFOUNDED_GROUND",
               "R.PREM.ONT.BRUTE_OR_REGRESS"]
            role := "Specifies the explanation and termination assumptions for the path."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.IBNSINA.SHIFA"
            readingIds := ["R.HISX.IBNSINA.SHIFA.MODAL_DEPENDENCE"]
            role :=
              "The Arabic text distinguishes necessary existence in itself from dependence on a cause. The accompanying Latin excerpt is from the medieval translation."
            kind := .textualWitness } ]
      formalStatement :=
        "Under grounding adequacy and well-founded sustenance, each entity present at the actual world and absent at some world has a nonempty sustaining path from a ground that exists at every world and depends on nothing."
      boundaryNote :=
        "Adequacy supplies a source for every actual contingent and transmits existence from a dependent to its source at each world. Well-foundedness supplies termination."
      flipsUnderReadings := ["R.PREM.ONT.BRUTE_OR_REGRESS"] }

  , { id := "K.ONT.002"
      domain := .ontologyAndGround
      title := "Acyclic sustenance suffices on a finite entity type"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Reality.GroundAndContingency.finite_contingent_reaches_ground
      dependsOn := ["K.ONT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds :=
              ["R.PREM.ONT.WELLFOUNDED_GROUND",
               "R.PREM.ONT.BRUTE_OR_REGRESS"]
            role := "Identifies the well-foundedness premise that finiteness and acyclicity establish here."
            kind := .formalPremise } ]
      formalStatement :=
        "In a finite entity type with adequate grounding and no nonempty sustaining cycle, each actual contingent lies at the end of a nonempty sustaining path from a self-existent ground."
      boundaryNote :=
        "Finiteness and acyclicity imply well-foundedness. Grounding adequacy is a separate premise. A single entity with no sustaining edges can exist at one world and be absent at another."
      flipsUnderReadings := ["R.PREM.ONT.BRUTE_OR_REGRESS"] }

  , { id := "K.ONT.003"
      domain := .ontologyAndGround
      title := "An adequate infinite regress can lack a ground"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.GroundAndContingency.endless_regress_without_ground
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds :=
              ["R.PREM.ONT.BRUTE_OR_REGRESS",
               "R.PREM.ONT.WELLFOUNDED_GROUND"]
            role := "The number model keeps explanatory adequacy while dropping well-foundedness."
            kind := .formalPremise } ]
      formalStatement :=
        "In the natural-number regress, grounding is adequate, dependence is asymmetric, and every entity is contingent. Sustenance fails to be well-founded. The model has neither a self-existent ground nor an external ground for the whole derivative series."
      boundaryNote :=
        "A larger number sustains each smaller one. Every number exists only at the designated Boolean world, and each has a sustaining predecessor."
      flipsUnderReadings := ["R.PREM.ONT.WELLFOUNDED_GROUND"] }

  , { id := "K.ONT.004"
      domain := .ontologyAndGround
      title := "An infinite regress can have a common external ground"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.GroundAndContingency.sustained_regress_with_ground
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds :=
              ["R.PREM.ONT.BRUTE_OR_REGRESS",
               "R.PREM.ONT.WELLFOUNDED_GROUND"]
            role := "Tests whether a nonterminating internal chain precludes an external source."
            kind := .formalPremise } ]
      formalStatement :=
        "In the extended regress, grounding is adequate and every numbered entity is contingent. The additional entity is both self-existent and an external ground for the entire derivative series, while sustenance still fails to be well-founded."
      boundaryNote :=
        "The extra entity exists at both worlds and directly sustains each numbered entity. The infinite chain among the numbered entities survives that addition."
      flipsUnderReadings := ["R.PREM.ONT.WELLFOUNDED_GROUND"] }

  , { id := "K.ONT.005"
      domain := .ontologyAndGround
      title := "Global modal collapse characterizes accessibility along equality"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Foundations.ModalAndOntology.KripkeFrame.collapse_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds :=
              ["R.PREM.ONT.GLOBAL_COLLAPSE_L4",
               "R.PREM.ONT.CREATIVE_FREEDOM_L0"]
            role := "The global-collapse reading requires every truth to persist along accessibility. Distinct accessible creation alternatives violate that condition."
            kind := .formalPremise } ]
      formalStatement :=
        "On any Kripke frame, the inclusion P ⊆ box P holds for every set of worlds P if and only if every accessibility edge has equal endpoints."
      boundaryNote :=
        "The quantifier over P ranges over all subsets of worlds. A singleton separates any two distinct endpoints, and a world may have no successors."
      flipsUnderReadings := ["R.PREM.ONT.CREATIVE_FREEDOM_L0"] }

  , { id := "K.ONT.006"
      domain := .ontologyAndGround
      title := "Giving is necessary exactly when refraining is unfitting"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Reality.GroundAndContingency.necessary_creation_iff_refraining_unfitting
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds := ["R.PREM.ONT.CREATIVE_FREEDOM_L0"]
            role := "An accessible outcome with no gift is a concrete way for the necessity condition to fail."
            kind := .formalPremise } ]
      formalStatement :=
        "Assume creative freedom, perfection throughout the accessible worlds, and at least one such world. Refraining is unfitting if and only if every accessible outcome is a gift and some particular fitting gift occurs at an accessible world."
      boundaryNote :=
        "Perfect choices must be fitting, every fitting option must be realizable, and outcomes must agree with choices at accessible worlds. The gift may vary across those worlds. When the accessible empty creation realizes the option of refraining, universal giving fails and the equivalence implies that refraining is fitting."
      flipsUnderReadings := ["R.PREM.ONT.CREATIVE_FREEDOM_L0"] }

  , { id := "K.ONT.007"
      domain := .ontologyAndGround
      title := "Classical attributes coexist with a contingent recipient in a model"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.ClassicalAttributesCoherence.Witness.jointConsistencyWitness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds := []
            role := "Supplies the notions of grounding adequacy and a contingent recipient used in the witness."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds := []
            role := "Frames the question of whether the source's attributes permit its willed acts to differ across scenes."
            kind := .formalPremise } ]
      formalStatement :=
        "There is a source model with the classical attributes, a nature account of moral status, and adequate grounding. Its source sustains a contingent stone of mass zero, classifies cruelty as evil, and wills different sets of acts in the empty scene and the scene in which that stone is at rest."
      boundaryNote :=
        "The witness uses quarry scenes. Power ranges over outcomes accessible in its agency frame, and omniscience requires knowledge to agree with truth at each scene in its information frame."
      flipsUnderReadings := [] }

  , { id := "K.ONT.008"
      domain := .ontologyAndGround
      title := "One atomic essence is shared in the three-person model"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy.one_indivisible_essence
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.TRINITARIAN_RELATIONAL_CONSISTENCY"
            readingIds := []
            role := "Supplies the one-essence model and its interpretation of indivisibility as atomicity."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.AQUINAS.ST"
            readingIds := ["R.HISX.AQUINAS.ST.RELATIONAL_AGENCY"]
            role := "Gives historical context for distinguishing persons while sharing one divine nature."
            kind := .textualWitness }
        , { sourceId := "SRC.HIS.DIDACHE"
            readingIds := []
            role := "Attests early post-apostolic triadic naming of Father, Son, and Holy Spirit in Didache 7.1."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.CONSTANTINOPLE.381"
            readingIds := ["R.HISX.CONSTANTINOPLE.381.COMMON_WORSHIP"]
            role := "Records the 381 CE conciliar confession placing Father, Son, and Holy Spirit together in shared divine worship and glory."
            kind := .textualWitness } ]
      formalStatement :=
        "There is exactly one essence borne by every person in the model, and the extent of each person's essence is an atom."
      boundaryNote :=
        "The essence type has a single constructor. Its extent is the singleton containing true in the inclusion order on sets of Booleans."
      flipsUnderReadings := [] }

  , { id := "K.ONT.009"
      domain := .ontologyAndGround
      title := "Origins and love alone cannot detect a shared nature"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Theology.TrinityRelationalOntologyAndSocialAnalogy.social_analogy_cannot_detect_shared_nature
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.TRINITARIAN_RELATIONAL_CONSISTENCY"
            readingIds := []
            role := "Identifies the shared-nature condition that a test restricted to relations would have to detect."
            kind := .formalPremise } ]
      formalStatement :=
        "No test of the fixed personal origin diagram and love relation decides, for every assignment of atomic natures to persons, whether all persons have the same nature."
      boundaryNote :=
        "One assignment gives every person the same singleton. A second gives each person their own singleton. Both leave the two inputs to the test identical."
      flipsUnderReadings := [] }

  , { id := "K.ONT.010"
      domain := .ontologyAndGround
      title := "Forgetting biological structure loses an isomorphism distinction"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.LayeredCategories.lifeToPhysics_not_equivalence
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
            readingIds :=
              ["R.PREMX.MATH.LAYERED_STRUCTURAL_REALISM",
               "R.PREMX.MATH.NOMINALIST_SYNTACTIC_COMPRESSION"]
            role := "Both readings interpret the loss of structure under the specified functor."
            kind := .formalPremise } ]
      formalStatement :=
        "The functor from living organisms to physical processes that forgets their metabolic organization fails to be a categorical equivalence."
      boundaryNote :=
        "Two organisms lie over the same physical repair process. Directed ancestry in one and symmetric shared lineage in the other prevent an isomorphism of organisms."
      flipsUnderReadings := [] }

  , { id := "K.ONT.011"
      domain := .ontologyAndGround
      title := "A bearer persists through complete material turnover"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TimeCausationAndPersistence.RenewalStage.persistence_through_complete_turnover
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds := ["R.PREM.ONT.NUMERICAL_CONTINUITY"]
            role := "Provides the numerical-continuity question tested by tracking a single stock through successive stages."
            kind := .formalPremise } ]
      formalStatement :=
        "For either stock in the renewal model, a forward path joins ticks zero and three of the same bearer. Their material sets are disjoint and their role-support relations are equal."
      boundaryNote :=
        "Each successor preserves the stock and advances the tick. The model identifies bearers by this lineage while its three occupied slots turn over."
      flipsUnderReadings := [] }

  , { id := "K.ONT.012"
      domain := .ontologyAndGround
      title := "Two distinct bearers can have identical labeled snapshots"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Reality.TimeCausationAndPersistence.RenewalStage.identical_labeled_snapshots_on_independent_histories
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.PERSONAL_IDENTITY_CONTINUITY"
            readingIds :=
              ["R.PREM.ONT.NUMERICAL_CONTINUITY",
               "R.PREM.ONT.QUALITATIVE_REPLICA"]
            role := "Distinguishes the same-bearer test from acceptance of a qualitatively matching replacement."
            kind := .formalPremise } ]
      formalStatement :=
        "Tick one of the false stock and tick three of the true stock have identical labeled snapshots and strictly ordered times. No forward path connects the earlier stage to the later one, and their bearers differ."
      boundaryNote :=
        "The snapshot records slot roles and maintenance edges. Bearer identity tracks stock. A rule accepting a qualitative replica can accept this match on the recorded features."
      flipsUnderReadings := ["R.PREM.ONT.QUALITATIVE_REPLICA"] }

  /- Physics and cosmology -/
  , { id := "K.PHY.001"
      domain := .physicsAndCosmology
      title := "Unique evolution need not select its law and parameter"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Physics.PhysicalLawContingencyAndFineTuning.law_internal_incompleteness
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
            readingIds := []
            role := "The parameter-space premise treats settings as inputs. The recurrence tests what follows from allowing two such inputs."
            kind := .formalPremise } ]
      formalStatement :=
        "Given two distinct permitted law-parameter settings and the same initial state, the recurrence has a unique history at each setting. Neither setting holds in every solution allowed by the menu."
      boundaryNote :=
        "The update is a deterministic function and the menu contains both settings. The two histories may coincide. The conflicting inputs suffice to defeat entailment."
      flipsUnderReadings := [] }

  , { id := "K.PHY.002"
      domain := .physicsAndCosmology
      title := "Two calibrations give stability probabilities of one percent and ten percent"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Physics.PhysicalLawContingencyAndFineTuning.continuous_prior_sensitivity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
            readingIds := ["R.PREMX.PHYS.UNIFORM_PARAMETER_MEASURE"]
            role := "Identifies the choice of measure on the parameter. Uniformity on the seed induces different coefficient laws."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
            readingIds := []
            role := "Provides context for parameter-window questions in astrophysics. The probabilities here come from the stated calibrations."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a uniform seed s on (0, 1], the coefficient 100s gives the stability window probability 1/100 and the coefficient 100s² gives it probability 1/10."
      boundaryNote :=
        "The window is the interval (-1, 1) where every perturbation decays in the linear recurrence. Both calibrations cover (0, 100], with different masses assigned to the window."
      flipsUnderReadings := [] }

  , { id := "K.PHY.003"
      domain := .physicsAndCosmology
      title := "Positive average recession bounds elapsed proper time in the past patch"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge.averaged_comoving_past_boundary
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BGV.2003"
            readingIds := ["R.EMP.BGV.BOUNDARY"]
            role := "Connects a positive expansion average to the question of finite past geodesic length."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.BGV_PAST_BOUNDARY"
            readingIds :=
              ["R.PREMX.PHYS.BGV_FINITE_PAST_BOUNDARY",
               "R.PREMX.PHYS.QUANTUM_BOUNCE_PAST_ETERNAL"]
            role := "The alternative past extension can remove the positive expansion bound needed on long segments."
            kind := .formalPremise } ]
      formalStatement :=
        "For a regular positive scale factor a and positive separation, momentum p, and h, suppose every past segment of proper duration greater than c has proper-time-weighted mean fractional recession at least h. The proper time from any s < t to t is then at most max(c, timelikeF(lorentz(a, p, t)) / h), ruling out past completeness on that patch."
      boundaryNote :=
        "The comoving separation, momentum p, and lower bound h are positive. On every segment the scale factor a is positive and differentiable with continuous derivative. The estimate requires the recession bound only beyond c."
      flipsUnderReadings := ["R.PREMX.PHYS.QUANTUM_BOUNCE_PAST_ETERNAL"] }

  , { id := "K.PHY.004"
      domain := .physicsAndCosmology
      title := "Lorentz boosts preserve and reflect strict causal precedence"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Physics.SpacetimeCausalityAndRelativity.causalFuture_boost_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.SPACETIME_FOLIATION_ETERNITY"
            readingIds := []
            role := "Identifies the relativistic causal relation common to the competing accounts of time."
            kind := .formalPremise } ]
      formalStatement :=
        "For a boost along a unit direction with speed parameter |v| < 1, the boosted event w lies in the causal future of the boosted event u exactly when w lies in the causal future of u."
      boundaryNote :=
        "The model is Minkowski spacetime over a real inner-product space. Causal precedence requires strictly increasing time and permits lightlike separation."
      flipsUnderReadings := [] }

  , { id := "K.PHY.005"
      domain := .physicsAndCosmology
      title := "An invariant family conserves its Noether charge"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Physics.NoetherSymmetryAndConservation.noether_of_invariant_family
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
            readingIds :=
              ["R.PREMX.PHYS.CLOSED_CONSERVATION_ONLY",
               "R.PREMX.PHYS.OPEN_SYSTEM_PROVIDENTIAL_COUPLING"]
            role := "Places conservation under a symmetry assumption. The interpretation of physical closure is separate from that assumption."
            kind := .formalPremise } ]
      formalStatement :=
        "Along an Euler-Lagrange trajectory, the Noether charge for a differentiable variation field has derivative zero at every time and is constant if the trajectory family preserves the Lagrangian and has the prescribed phase variation."
      boundaryNote :=
        "The family equals the original trajectory at parameter zero. At every time its phase derivative there is (ξ, dξ/dt), and the Lagrangian value is invariant for every parameter and time."
      flipsUnderReadings := [] }

  , { id := "K.PHY.006"
      domain := .physicsAndCosmology
      title := "Finite local models satisfy the CHSH bound"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Physics.QuantumEntanglementAndBellInequality.LocalModel.chsh_le_two
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BELL.2015"
            readingIds := ["R.EMP.BELL.NONLOCAL_CORRELATION"]
            role := "The Bell experiment uses the local bound of 2 as its comparison value."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For every finite local hidden-state model and every choice of two settings per party, the absolute value of the CHSH combination of correlations is at most 2."
      boundaryNote :=
        "Each correlation averages the product of two local response means against one setting-independent probability distribution. Each mean lies in [-1, 1]."
      flipsUnderReadings := [] }

  , { id := "K.PHY.007"
      domain := .physicsAndCosmology
      title := "Four singlet correlations rule out a finite local representation"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Physics.QuantumEntanglementAndBellInequality.no_local_model_for_singlet
      dependsOn := ["K.PHY.006"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BELL.2015"
            readingIds :=
              ["R.EMP.BELL.NONLOCAL_CORRELATION",
               "R.EMP.BELL.ONTOLOGY_UNDERDETERMINED"]
            role := "Connects the local-model test to Bell measurements. The four ideal correlations used in the proof are specified mathematically."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Every finite local hidden-state model with Boolean settings disagrees with the singlet correlation at some setting pair when Alice uses angles 0 and π/2 and Bob uses π/4 and 3π/4."
      boundaryNote :=
        "The exclusion uses a single prior and bounded local response means. Ordering Alice's settings as π/2 then 0 and Bob's as π/4 then 3π/4 gives absolute CHSH value 2√2."
      flipsUnderReadings := [] }

  , { id := "K.PHY.008"
      domain := .physicsAndCosmology
      title := "A remote measurement choice preserves each local marginal"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Physics.QuantumEntanglementAndBellInequality.no_signaling
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BELL.2015"
            readingIds := ["R.EMP.BELL.ONTOLOGY_UNDERDETERMINED"]
            role := "Provides the Bell-correlation context for distinguishing the joint distribution from either local marginal."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a finite-dimensional bipartite density state and finite local measurements, Alice's probability of each outcome is unchanged when Bob switches measurements and his outcomes are summed out. The corresponding equality holds for Bob's probabilities when Alice switches measurements."
      boundaryNote :=
        "The joint probabilities use local positive operator-valued measures whose effects sum to the identity. The two remote measurements may have different finite outcome types."
      flipsUnderReadings := [] }

  , { id := "K.PHY.009"
      domain := .physicsAndCosmology
      title := "A record of the reduced Bell state cannot recover its relative sign"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Physics.QuantumDecoherenceAndMeasurement.no_pointer_decoder
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
            readingIds := ["R.EMPX.ZUREK.DECOHERENCE_APPEARANCE_LIMIT"]
            role := "Motivates the distinction between information in a pointer record and phase information in the joint state."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any record function on single-qubit operators, there is no decoder that recovers the Boolean sign for both Bell states from the record of their partial trace."
      boundaryNote :=
        "Both signs give the same reduced operator. The counterexample applies to records formed after the probe is traced out."
      flipsUnderReadings := [] }

  , { id := "K.PHY.010"
      domain := .physicsAndCosmology
      title := "Strict entropy gain requires mixing unequal input masses"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Physics.ThermodynamicsEntropyAndArrowOfTime.markov_entropy_lt_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
            readingIds := []
            role := "Supplies the finite mixing model for studying strict entropy gain."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Supplies the discrete entropy used on both sides of the update."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a finite probability law p and a doubly stochastic matrix T, Shannon entropy strictly increases under T exactly when some output row has positive entries in two columns whose input masses differ."
      boundaryNote :=
        "The test uses the positive support of a single row. Mixing equal masses within every row leaves entropy unchanged under the doubly stochastic update."
      flipsUnderReadings := [] }

  , { id := "K.PHY.011"
      domain := .physicsAndCosmology
      title := "The fair-bit reset has an exact isothermal heat threshold"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Physics.ThermodynamicsEntropyAndArrowOfTime.landauer_heat_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.LANDAUER.1961"
            readingIds := []
            role := "Gives the theoretical heat floor for erasing one bit."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.THERMODYNAMIC_ERASURE_COST"
            readingIds := ["R.PREMX.PHYS.LANDAUER_HEAT_FLOOR"]
            role := "Identifies the fair-bit, isothermal interpretation of the threshold."
            kind := .formalPremise } ]
      formalStatement :=
        "For positive Boltzmann constant kB and bath temperature T, the isothermal entropy change of the fair-bit reset is nonnegative exactly when heat delivered to the bath is at least kB T ln(2). This threshold is positive."
      boundaryNote :=
        "The input bit is equiprobable, the channel resets it to a fixed value, and the balance counts the bath at temperature T. Equality gives zero total entropy change."
      flipsUnderReadings := [] }

  , { id := "K.PHY.012"
      domain := .physicsAndCosmology
      title := "A strictly rising entropy path starts below its ceiling"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Physics.ThermodynamicsEntropyAndArrowOfTime.ReversibleDynamics.past_hypothesis_necessity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
            readingIds :=
              ["R.PREMX.PHYS.PAST_HYPOTHESIS_LOW_ENTROPY",
               "R.PREMX.PHYS.TYPICALITY_FLUCTUATION_ARROW"]
            role := "Both readings can use the pathwise initial inequality. Its magnitude and the origin of the path require further assumptions."
            kind := .formalPremise } ]
      formalStatement :=
        "In reversible dynamics, suppose entropy is invariant under reversal and bounded above by B. Every valid finite path with at least one transition and strict entropy increase at each transition starts below B. Its reversed path is valid and has strictly decreasing entropy."
      boundaryNote :=
        "Strict growth is assumed at each forward step. Reversal preserves the observable. The upper bound can be any ceiling, and the result supplies no numerical size for the initial gap."
      flipsUnderReadings := [] }

  /- Mathematics and information -/
  , { id := "K.MAT.001"
      domain := .mathematicsAndInformation
      title := "A natural-number rank makes the edge relation well-founded"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Foundations.CausalGraphsAndProvenance.RankedDAG.wellFounded
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.CAUSAL_DAG_ACYCLICITY_PROVENANCE"
            readingIds := ["R.PREMX.MATH.ACYCLIC_RANKED_PROVENANCE"]
            role := "Specifies the strict edge ranking used to justify induction over predecessors."
            kind := .formalPremise } ]
      formalStatement :=
        "Every directed graph equipped with a natural-number rank that strictly increases along each edge has a well-founded edge relation."
      boundaryNote :=
        "Following an edge to a predecessor strictly decreases its rank. The vertex type may be infinite."
      flipsUnderReadings := [] }

  , { id := "K.MAT.002"
      domain := .mathematicsAndInformation
      title := "There is no uniform probability measure on the natural numbers"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Foundations.ProbabilityAndBayesianInference.not_uniform_nat
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := []
            role := "The probability premise records the obstruction to a uniform prior on a countably infinite discrete space."
            kind := .formalPremise } ]
      formalStatement :=
        "No probability measure on the natural numbers assigns every singleton the same mass as the singleton containing zero."
      boundaryNote :=
        "The natural numbers form a countably infinite discrete space. Equal positive singleton masses have infinite total mass, and equal zero masses have zero total mass."
      flipsUnderReadings := [] }

  , { id := "K.MAT.003"
      domain := .mathematicsAndInformation
      title := "Conditioning again on the same event gives a Bayes factor of one"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Foundations.ProbabilityAndBayesianInference.eventBayesFactor_repeat
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role := "Specifies the likelihood-ratio update after incorporating the observation in both histories."
            kind := .formalPremise } ]
      formalStatement :=
        "For a finite measure and measurable events H, K, E with both H ∩ E and K ∩ E of nonzero measure, the Bayes factor for E comparing H ∩ E with K ∩ E is the positive factor 1."
      boundaryNote :=
        "Both H ∩ E and K ∩ E are subsets of E. Conditional on either one having occurred, the probability of E is 1."
      flipsUnderReadings := [] }

  , { id := "K.MAT.004"
      domain := .mathematicsAndInformation
      title := "Uniform mass maximizes entropy on a finite alphabet"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Foundations.InformationAndCoding.uniform_maximizes
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Supplies the discrete entropy and the uniform comparison distribution."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "On any nonempty finite alphabet, the Shannon entropy of a probability mass function is at most the entropy of the uniform mass function on the same alphabet."
      boundaryNote :=
        "The masses must be nonnegative and sum to one on the chosen alphabet. Both entropies sum over that alphabet and use bits."
      flipsUnderReadings := [] }

  , { id := "K.MAT.005"
      domain := .mathematicsAndInformation
      title := "Zero mutual information characterizes independence"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Foundations.InformationAndCoding.mutualInformation_eq_zero_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Supplies the mutual information of a joint distribution on two finite alphabets."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "A probability law on a product of two finite alphabets has zero mutual information if and only if each joint mass equals the product of its two marginal masses."
      boundaryNote :=
        "The joint table must have nonnegative entries and total mass one. The characterization includes rows and columns of marginal mass zero."
      flipsUnderReadings := [] }

  , { id := "K.MAT.006"
      domain := .mathematicsAndInformation
      title := "A binary symmetric channel has single-use capacity 1 minus binary entropy"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Foundations.InformationAndCoding.bsc_capacity
      dependsOn := ["K.MAT.004"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Provides the channel-capacity question specialized here to one binary symmetric channel."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a binary symmetric channel with crossover probability ε in [0, 1], the greatest one-use mutual information over all Boolean input laws is 1 minus the binary entropy of ε in bits."
      boundaryNote :=
        "The crossover probability is the same for both inputs. The fair input attains the maximum, including at ε = 0 and ε = 1."
      flipsUnderReadings := [] }

  , { id := "K.MAT.007"
      domain := .mathematicsAndInformation
      title := "Output entropy and mutual information do not determine bit agreement"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Foundations.InformationAndCoding.no_agreementMass_from_information
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Defines the two information statistics held fixed in the counterexample."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
            readingIds := ["R.EMPX.KOLCHINSKY.SEMANTIC_VIABILITY_SPLIT"]
            role := "Motivates asking which distinctions a correlation statistic preserves. The target tested here is bit agreement."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "No function of output entropy and mutual information returns the probability of equal input and output bits for every normalized joint law on two bits."
      boundaryNote :=
        "A fair bit copied faithfully and a fair bit inverted both have one bit of output entropy and one bit of mutual information. Their agreement probabilities under the identity reading are 1 and 0."
      flipsUnderReadings := [] }

  , { id := "K.MAT.008"
      domain := .mathematicsAndInformation
      title := "Uniquely decodable binary words obey the Kraft-McMillan bound"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility.kraft_mcmillan
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role := "Uses the same dyadic length weights for prefix-free descriptions, a special case of unique decodability."
            kind := .formalPremise } ]
      formalStatement :=
        "For a finite set of uniquely decodable binary codewords, the sum over the set of 2 raised to the negative word length is at most 1."
      boundaryNote :=
        "Unique decodability concerns concatenations of codewords. Prefix freedom is a sufficient special case of the hypothesis."
      flipsUnderReadings := [] }

  , { id := "K.MAT.009"
      domain := .mathematicsAndInformation
      title := "Short programs cover only a bounded fraction of fixed-length words"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility.incompressible_fraction
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.KOLMOGOROV.1965"
            readingIds := []
            role := "Supplies the program-length notion of descriptive complexity."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.MATH.KOLMOGOROV_INCOMPRESSIBILITY"
            readingIds := ["R.PREMX.MATH.SHORT_PROGRAM_STRUCTURE_SIGNAL"]
            role := "Identifies the counting bound behind the short-description reading."
            kind := .formalPremise } ]
      formalStatement :=
        "For any binary-word machine and natural numbers n and c, at least a fraction 1 - 2^(-c) of the words of length n have no program shorter than n - c that outputs them."
      boundaryNote :=
        "The fraction counts each of the 2^n words once. Subtraction in the length threshold is truncated at zero, and words with no program are included."
      flipsUnderReadings := [] }

  , { id := "K.MAT.010"
      domain := .mathematicsAndInformation
      title := "Universal program-length complexity is uncomputable"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility.kolmogorov_not_computable
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.CHAITIN.1966"
            readingIds := ["R.EMPX.CHAITIN.INCOMPRESSIBILITY_BOUND"]
            role := "Supplies the question of computing shortest program lengths for finite binary outputs."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For any universal binary-word machine U, no total computable function from words to natural numbers agrees on every word with the minimum length of a U-program for that word."
      boundaryNote :=
        "Universality means each partial recursive decoder can be simulated by prepending a fixed header to its input. Agreement is required on all finite binary words."
      flipsUnderReadings := [] }

  , { id := "K.MAT.011"
      domain := .mathematicsAndInformation
      title := "A point-surjective table forces a fixed point"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel.lawvere
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
            readingIds := []
            role := "Identifies the diagonal representation assumption used in this fixed-point result."
            kind := .formalPremise } ]
      formalStatement :=
        "If every function from A to Y occurs as a row of a table A × A → Y, then every function f from Y to Y has a fixed point."
      boundaryNote :=
        "The table must represent every row pointwise. In particular it must represent the row sending a to f applied to the diagonal entry at (a, a)."
      flipsUnderReadings := [] }

  , { id := "K.MAT.012"
      domain := .mathematicsAndInformation
      title := "Some standard arithmetic truth is independent of Peano arithmetic"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel.peano_godel
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
            readingIds :=
              ["R.PREMX.MATH.TRUTH_TRANSCENDS_SYNTAX",
               "R.PREMX.MATH.FORMALIST_SYNTAX_SCOPE"]
            role := "The two readings interpret the gap between standard truth and derivability in this fixed theory."
            kind := .formalPremise } ]
      formalStatement :=
        "There is an arithmetic sentence true in the standard natural numbers for which Peano arithmetic proves neither the sentence nor its negation."
      boundaryNote :=
        "The proof uses the standard natural-number model and the proof predicate for Peano arithmetic. Both independence tests concern derivability in that particular theory."
      flipsUnderReadings := [] }

  /- Biology and origins -/
  , { id := "K.BIO.001"
      domain := .biologyAndOrigins
      title := "Entropy export can offset a fall in internal entropy"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux.secondLaw_iff_export
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
            readingIds := []
            role := "Places the entropy balance in the context of a system exchanging energy with its environment."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In the reservoir model, whenever the final internal entropy is at most the initial value, total entropy change is nonnegative if and only if the entropy exported to the reservoir is at least the magnitude of the internal change."
      boundaryNote :=
        "The balance adds the internal change to the oriented integral of continuous nonnegative exported power divided by a fixed positive temperature. The criterion includes unchanged internal entropy."
      flipsUnderReadings := [] }

  , { id := "K.BIO.002"
      domain := .biologyAndOrigins
      title := "Strict yield loss requires exposure and positive baseline rates"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Physics.InformationThermodynamicsAndLife.onePotYield_lt_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.POWNER.GIANNI.ABIOGENESIS"
            readingIds := ["R.EMPX.GIANNI.LOW_YIELD_FIDELITY_BOTTLENECK"]
            role := "Provides experimental context for yield losses in multistage prebiotic chemistry."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
            readingIds := []
            role := "Specifies the product model and its assumed penalty at exposed stages."
            kind := .formalPremise } ]
      formalStatement :=
        "For finitely many stages with rates in [0, 1] and a common retention factor α in [0, 1), the one-pot yield is strictly smaller than the staged yield exactly when at least one stage is exposed and every nominal stage rate is positive."
      boundaryNote :=
        "Both yields are products. Each exposed rate receives the same factor. An empty exposure set or a zero nominal rate prevents strict loss."
      flipsUnderReadings := [] }

  , { id := "K.BIO.003"
      domain := .biologyAndOrigins
      title := "Persistence, boundary maintenance, and coded translation vary independently"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Physics.InformationThermodynamicsAndLife.Organization.three_axis_independence
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
            readingIds := []
            role := "Frames the question of which functions must occur together at an origin. The witnesses test logical dependence in the specified model."
            kind := .formalPremise } ]
      formalStatement :=
        "For every Boolean triple there is an organization in which differential persistence, boundary maintenance, and coded translation have exactly the three specified truth values, in that order."
      boundaryNote :=
        "The witnesses use the same finite carriers. Their offspring counts, boundary update, and expression function can vary independently in the definition of an organization."
      flipsUnderReadings := [] }

  , { id := "K.BIO.004"
      domain := .biologyAndOrigins
      title := "The Price equation separates selection and transmission"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Biology.EvolutionaryPopulationGenetics.Population.price_equation
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
            readingIds :=
              ["R.PREMX.BIO.CONTINGENCY_DOMINATED_EVOLUTION",
               "R.PREMX.BIO.CONVERGENCE_CONSTRAINED_ATTRACTORS"]
            role := "Identifies the selection covariance and the transmission term that the two readings emphasize differently."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.CAMBRIAN.2018"
            readingIds := []
            role := "Supplies high-precision U-Pb chronostratigraphy (539 Myr, [535, 543] Myr) for the rapid Cambrian metazoan radiation that empirically frames evolutionary selection-rate and contingency-vs-convergence debates."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a finite population with nonnegative fitness w and positive mean fitness, the selected mean of descendant trait z′ minus the parental mean of z equals (Cov(w, z) + E[w(z′ - z)]) / E[w], with expectations taken in the parental population."
      boundaryNote :=
        "Descendants are grouped by parental type. Their frequencies are proportional to parental frequency times w, and z′ is the mean descendant trait for each type."
      flipsUnderReadings := [] }

  , { id := "K.BIO.005"
      domain := .biologyAndOrigins
      title := "The change in mean fixed fitness equals variance divided by mean fitness"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Biology.EvolutionaryPopulationGenetics.Population.fisher_fundamental_theorem
      dependsOn := ["K.BIO.004"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
            readingIds := ["R.PREMX.BIO.CONVERGENCE_CONSTRAINED_ATTRACTORS"]
            role := "Identifies the fixed-fitness selection result invoked in accounts of convergence."
            kind := .formalPremise } ]
      formalStatement :=
        "For a finite population with nonnegative type fitness and positive mean fitness, the change in mean fitness after one selection step equals the parental fitness variance divided by the parental mean fitness."
      boundaryNote :=
        "Selection reweights each parental type by its fitness and uses that same fitness function for the descendant mean. Zero parental variance gives zero change."
      flipsUnderReadings := [] }

  , { id := "K.BIO.006"
      domain := .biologyAndOrigins
      title := "Transmission can reverse a positive selection response"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Biology.EvolutionaryPopulationGenetics.Examples.price_reversal_counterexample
      dependsOn := ["K.BIO.004"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
            readingIds := ["R.PREMX.BIO.CONTINGENCY_DOMINATED_EVOLUTION"]
            role := "Supplies the transmission-bias case in which the positive selection term and total change have opposite signs."
            kind := .formalPremise } ]
      formalStatement :=
        "In the balanced two-type population, assigning trait zero to every descendant gives a selection term of 1/4, a transmission term of -3/4, and a change in mean trait of -1/2."
      boundaryNote :=
        "The parental types are equally frequent. The type with trait one has fitness three, and the type with trait zero has fitness one. The descendant trait can differ from the parental trait."
      flipsUnderReadings := [] }

  , { id := "K.BIO.007"
      domain := .biologyAndOrigins
      title := "A universal genealogical ancestor can transmit zero tracked loci"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Foundations.CausalGraphsAndProvenance.PedigreeGraph.fourPerson_universal_zero_blocks_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
            readingIds := ["R.EMPX.GENOMICS.STRUCTURED_POPULATION_ANCESTRY"]
            role := "Provides the genomic ancestry context. The pedigree distinguishes occupying an ancestral slot from transmitting a tracked locus."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.HOMO.SAPIENS.HUBLIN"
            readingIds := []
            role := "Supplies the Jebel Irhoud fossil horizon (315 kyr, [280, 350] kyr) calibrating the deep-time depth of anatomically modern Homo sapiens pedigrees relative to tracked genetic loci."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In the four-person pedigree with a finite nonempty panel of loci, the following conjunction holds exactly at depths g ≥ 2. Founder (false, false) is a genealogical ancestor of every member of generation g and contributes no tracked locus to any of them."
      boundaryNote :=
        "There are four individuals per cohort. A child's second coordinate selects its pair of parents, and transmission always picks the second parental homolog at each tracked locus. The threshold is specific to this pedigree."
      flipsUnderReadings := [] }

  , { id := "K.BIO.008"
      domain := .biologyAndOrigins
      title := "A developmental trajectory stays healthy exactly while shocks respect its barrier"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Biology.DevelopmentalMorphogenesisAndCanalization.canalization_stability
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.TELEONOMY_VS_DESIGN_INFERENCE"
            readingIds := ["R.PREMX.BIO.TELEONOMY_EVOLVED_CHECKPOINTS"]
            role := "Identifies canalization as the robustness property. The criterion uses the supplied landscape and shock sequence."
            kind := .formalPremise } ]
      formalStatement :=
        "Starting healthy at any visit, the trajectory stays healthy at every elapsed time through n if and only if each of the first n shocks has magnitude at most the barrier at its own visit."
      boundaryNote :=
        "The landscape has a positive, nondecreasing barrier. The healthy branch changes only on a strict exceedance, so a shock equal to the barrier leaves that branch stable."
      flipsUnderReadings := [] }

  , { id := "K.BIO.009"
      domain := .biologyAndOrigins
      title := "Loss of a sole basal producer removes viability downstream"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Biology.EcosystemTrophicNetworksAndResilience.keystone_cascade
      dependsOn := ["K.MAT.001"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
            readingIds := []
            role := "Supplies the keystone-loss and functional-redundancy question for the food web."
            kind := .formalPremise } ]
      formalStatement :=
        "In a ranked food web where every basal vertex is a primary producer, assume every primary producer reaching a guild member is the same basal producer. Each guild member distinct from that producer is viable in the original web and loses viability when the producer is deleted."
      boundaryNote :=
        "Viability means reachability from a primary producer. Multiple routes from the same producer are compatible with the sole-source hypothesis. A route from a distinct primary producer to the member violates it."
      flipsUnderReadings := [] }

  , { id := "K.BIO.010"
      domain := .biologyAndOrigins
      title := "Subthreshold biomass converges to zero in the Allee model"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Biology.EcosystemTrophicNetworksAndResilience.AlleeModel.subcritical_extinction
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.BIO.ECOLOGICAL_STEWARDSHIP_DISCOUNTING"
            readingIds := []
            role := "Supplies the ecological threshold context. This entry measures extinction by the limit of biomass under a specified update."
            kind := .formalPremise } ]
      formalStatement :=
        "Iterating the Allee model's unforced cubic update from any nonnegative biomass strictly below its threshold gives a sequence converging to zero."
      boundaryNote :=
        "The rate lies in (0, 1], and the threshold lies strictly between zero and carrying capacity. Extinction here means convergence as the number of updates tends to infinity."
      flipsUnderReadings := [] }

  , { id := "K.BIO.011"
      domain := .biologyAndOrigins
      title := "Reciprocal withholding can stabilize mutual cooperation"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Biology.SymbiosisMutualismAndParasitism.reciprocal_mutualism_stability
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
            readingIds := []
            role := "The source includes conflict suppression in transitions to cooperation. The theorem specifies a two-partner payoff model for that question."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.BIO.EVOLUTIONARY_CONTINGENCY_CONVERGENCE"
            readingIds := ["R.PREMX.BIO.CONVERGENCE_CONSTRAINED_ATTRACTORS"]
            role := "Identifies local attraction as one precise form of evolutionary convergence."
            kind := .formalPremise } ]
      formalStatement :=
        "If each partner's cooperation cost is less than its benefit times the fraction withheld from a cheater, cooperation benefits both and is a strict equilibrium. There are a, b in (0, 1) such that both cooperation frequencies tend to 1 from every start in [a, 1] × [b, 1]."
      boundaryNote :=
        "The modeled benefits and costs lie in (0, 1], and withheld fractions lie in [0, 1]. The convergence result concerns the simultaneous selection update on the stated rectangle of starting frequencies."
      flipsUnderReadings := [] }

  , { id := "K.BIO.012"
      domain := .biologyAndOrigins
      title := "The same observed signs can accompany different pain states"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Biology.BioethicsEmbodiedVulnerabilityAndCare.no_exact_pain_readout
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.NOCICEPTION.SNEDDON"
            readingIds :=
              ["R.EMP.NOCICEPTION.AFFECTIVE_PAIN_EVIDENCE",
               "R.EMP.NOCICEPTION.REFLEX_THRESHOLD_CAUTION"]
            role := "Provides the competing interpretations of nociceptive and behavioral evidence."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.BIO.SENTIENT_NOCICEPTION_MORAL_WEIGHT"
            readingIds := ["R.PREMX.BIO.SIGNAL_ONLY_WELFARE_TRIAGE"]
            role := "Identifies the observable signs available to a signal-only assessment. The theorem tests exact classification."
            kind := .formalPremise } ]
      formalStatement :=
        "For every Boolean pain classifier using the three welfare signs, and for either value of costly avoidance, there is an encounter with positive nociception, positive guarding, and that avoidance value on which the classifier is wrong."
      boundaryNote :=
        "The encounter model allows felt pain to go unexpressed and a separate motive to cause avoidance. Both pain states can therefore produce the same three signs."
      flipsUnderReadings := [] }
  ]

theorem foundationsAndScienceConclusions_ids_nodup :
    DDF.Sources.listNoDups (foundationsAndScienceConclusions.map ConclusionEntry.id) = true := by decide

theorem foundationsAndScienceConclusions_count :
    44 ≤ foundationsAndScienceConclusions.length := by decide

theorem foundationsAndScienceConclusions_exact_counts :
    foundationsAndScienceConclusions.length = 48 ∧
    foundationsAndScienceConclusions.countP (fun e => e.domain == .ontologyAndGround) = 12 ∧
    foundationsAndScienceConclusions.countP (fun e => e.domain == .physicsAndCosmology) = 12 ∧
    foundationsAndScienceConclusions.countP (fun e => e.domain == .mathematicsAndInformation) = 12 ∧
    foundationsAndScienceConclusions.countP (fun e => e.domain == .biologyAndOrigins) = 12 := by decide

end DDF.Kernel
