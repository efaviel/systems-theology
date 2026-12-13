import DDF.Kernel.ConclusionSchema
import DDF.Interop
import DDF.Groundings
import DDF.DeepReality

/-!
# Deep foundations and groundings

A reading listed under `flipsUnderReadings` changes a hypothesis, excludes a
witness, or changes the criterion used to apply the theorem.
-/

namespace DDF.Kernel

def deepFoundationsAndGroundingsConclusions : List ConclusionEntry :=
  /- Ontology and ground -/
  [ { id := "K.ONT.013"
      domain := .ontologyAndGround
      title := "A modal ultrafilter on a finite entity type singles out one bearer per world"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.BenzmuellerModalUltrafilter.PositivityFilter.existsUnique_godlike_of_finite
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.OT.ISA.44.6"
            readingIds := ["R.OT.ISA.44.6.SOLE_GOD"]
            role :=
              "Isaiah names the first and last as the sole divine king. Identifying that king with the formal bearer would require an interpretation of positivity."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.MAIMONIDES.GUIDE"
            readingIds := ["R.HISX.MAIMONIDES.GUIDE.NEGATIVE_ATTRIBUTES"]
            role :=
              "Maimonides restricts affirmative predication about God, a substantive issue in interpreting the model's positive properties."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.JOHNDAMASCUS.FIDE"
            readingIds := ["R.HISX.JOHNDAMASCUS.FIDE.EPISTEMIC_LIMIT"]
            role :=
              "John distinguishes knowing that God exists from comprehending the divine essence. Uniqueness here concerns a predicate with a specified extension."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.ISA.40.25-28"
            readingIds := ["R.OT.ISA.40.25-28.INCOMPARABLE_CREATOR"]
            role :=
              "Isaiah asks what could be compared to the Creator and describes the Creator's understanding as unsearchable. The filter model requires an explicit criterion for comparison."
            kind := .thematicParallel } ]
      formalStatement :=
        "For a finite entity type and a positivity filter whose fiber at every world is an ultrafilter, each world has exactly one entity possessing every property positive there."
      boundaryNote :=
        "Positivity is membership of the property's extension in that world's filter. The uniqueness quantifier ranges over entities within a single world."
      flipsUnderReadings := [] }

  , { id := "K.ONT.014"
      domain := .ontologyAndGround
      title := "Modal collapse is equivalent to persistence of positivity"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Interop.BenzmuellerModalUltrafilter.modal_collapse_iff_positivity_rigidity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MODAL_COLLAPSE_BARRIER"
            readingIds :=
              ["R.PREM.ONT.GLOBAL_COLLAPSE_L4",
               "R.PREM.ONT.CREATIVE_FREEDOM_L0"]
            role :=
              "Sets the scope of global collapse. A genuinely open creative alternative supplies a proposition whose truth changes across an edge."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.ALGHAZALI.TAHAFUT"
            readingIds := ["R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING"]
            role :=
              "Al-Ghazali distinguishes an eternal will from a necessarily eternal effect. This makes persistence of all truths a substantive additional assumption."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.CR.REV.4.8-11"
            readingIds := ["R.CR.REV4.VOLITIONAL_CREATION_CONTINGENCY"]
            role :=
              "The hymn attributes the existence of creatures to divine will. Its contingent reading gives a theological reason to examine the rigidity premise."
            kind := .thematicParallel }
        , { sourceId := "SRC.PREMX.RIVAL.PANENTHEISM_COSMIC_MIND"
            readingIds := ["R.PREMX.RIVAL.PANENTHEISTIC_INTERIOR_COSMOS"]
            role :=
              "An essentially interior cosmos would make that particular relation necessary. Global collapse tests all propositions, a stronger requirement."
            kind := .formalPremise } ]
      formalStatement :=
        "On any Kripke frame with a modal ultrafilter of positive properties, every proposition true at a world holds at all its accessible worlds if and only if positivity of every world-dependent property persists along every accessibility edge."
      boundaryNote :=
        "The validity test ranges over all subsets of worlds. Lifting a proposition to a property constant across entities recovers its truth from positivity in each proper filter."
      flipsUnderReadings := ["R.PREM.ONT.CREATIVE_FREEDOM_L0"] }

  , { id := "K.ONT.015"
      domain := .ontologyAndGround
      title := "The Barcan formula detects shrinking domains"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Interop.HigherOrderModalLogicQuantifiers.VaryingDomainFrame.barcanValid_iff_shrinking
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds := ["R.PREM.ONT.WELLFOUNDED_GROUND"]
            role :=
              "Supplies the distinction between an entity's existence at the actual world and its existence elsewhere. Domain inclusion here concerns that existence coordinate."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.PS.104.24-30"
            readingIds := ["R.OT.PS.104.24-30.CREATURELY_DEPENDENCE"]
            role :=
              "The psalm depicts creatures perishing and being created as breath is withdrawn and sent. Treating successive populations as actualist domains requires a choice of accessibility."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.PS.33.6-9"
            readingIds := ["R.OT.PS.33.6-9.EFFECTIVE_WORD"]
            role :=
              "The heavens coming to be at a word illustrate the domain question. An individual present after a creative act can be absent before it."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.ROM.4.17"
            readingIds := ["R.PAUL.ROM.4.17.PROMISSORY_CALL"]
            role :=
              "Paul invokes the one who gives life to the dead and calls things that do not exist. A model of that language must specify who belongs to each world's domain."
            kind := .thematicParallel } ]
      formalStatement :=
        "On a varying-domain frame, the inference from 'each presently existing individual necessarily satisfies P' to 'necessarily, every existing individual satisfies P' is valid at every world for every predicate P exactly when, on every accessibility edge from w to v, the domain at v is contained in the domain at w."
      boundaryNote :=
        "The individuals come from one ambient type. A successor containing a new individual supplies a counterexample by assigning that individual a predicate that fails there."
      flipsUnderReadings := [] }

  , { id := "K.ONT.016"
      domain := .ontologyAndGround
      title := "Löb validity characterizes transitive, conversely well-founded access"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Groundings.FoundationModalProvabilityBridge.valid_loeb_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.STEMMA_MODAL_DEPTH_LIMIT"
            readingIds := ["R.PREMX.MATH.FINITE_DEPTH_STEMMA_UNDERDETERMINED"]
            role :=
              "Distinguishes evidence from a bounded modal neighborhood from a global termination condition. Löb validity tests all valuations on the whole frame."
            kind := .formalPremise }
        , { sourceId := "SRC.PREM.CONTINGENCY_GROUND"
            readingIds := ["R.PREM.ONT.BRUTE_OR_REGRESS"]
            role :=
              "An endless succession of explanatory steps illustrates the failure of converse well-foundedness if accessibility follows those steps."
            kind := .formalPremise } ]
      formalStatement :=
        "On any Kripke frame, □(□p → p) → □p holds at every world under every valuation of its single propositional letter if and only if accessibility is transitive and its reverse relation is well-founded."
      boundaryNote :=
        "Well-foundedness is tested in the direction of travel to accessible worlds. The valuation may assign p any set of worlds."
      flipsUnderReadings := [] }

  , { id := "K.ONT.017"
      domain := .ontologyAndGround
      title := "A complete theory can have two nonisomorphic models"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Groundings.MathlibModelTheorySemanticsBridge.complete_theory_distinct_models
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
            readingIds :=
              ["R.PREMX.MATH.LAYERED_STRUCTURAL_REALISM",
               "R.PREMX.MATH.NOMINALIST_SYNTACTIC_COMPRESSION"]
            role :=
              "Poses the question of what a description retains of structure. Here the description includes the entire first-order theory and the comparison tests isomorphism."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.NAGARJUNA.MMK"
            readingIds := ["R.HISX.NAGARJUNA.MMK.DEPENDENT_DESIGNATION"]
            role :=
              "Dependent designation in the verse gives a philosophical reason to distinguish naming from fixing an intrinsic nature. The model comparison makes the narrower distinction between sentence truth and isomorphism."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.DEUT.29.29"
            readingIds := ["R.OTTH.DEUT.29.29.BOUNDARY"]
            role :=
              "The passage distinguishes disclosed matters from hidden ones. In the formal example the disclosed information is specified exactly by a theory."
            kind := .thematicParallel } ]
      formalStatement :=
        "In the specified language, the complete theory of the named-point structure on the natural numbers is complete and is modeled both by that structure and by the named-point structure on the power set of the natural numbers. The two structures are elementarily equivalent and admit no isomorphism."
      boundaryNote :=
        "The language has two constants, one unary operation and three unary predicates. The carriers have different cardinalities despite agreeing on every sentence in this language."
      flipsUnderReadings := [] }

  , { id := "K.ONT.018"
      domain := .ontologyAndGround
      title := "Ground, contingency, a personal floor and redress realize all sixteen patterns"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.DeepReality.FormalProofsOfNonRedundancyMaster.EthicalCore.witnesses_cover
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.PLATO.REPUBLIC"
            readingIds := ["R.HISX.PLATO.REPUBLIC.GOOD_AS_GROUND"]
            role :=
              "The Good grounds intelligibility and being in the sun analogy. This supplies a philosophical reading of ground beyond the witness model's two-state sustenance relation."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.ARISTOTLE.METAPHYS"
            readingIds := ["R.HISX.ARISTOTLE.METAPHYS.FINAL_CAUSE"]
            role :=
              "Aristotle describes the mover as an object of desire. Interpreting the common source as a final cause would add that mode of explanation."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.KANT.KPV"
            readingIds := ["R.HISX.KANT.KPV.PRACTICAL_POSTULATES"]
            role :=
              "Kant reasons from the highest good to practical postulates. A connection of moral order to a divine ground would require a premise linking the model's independently variable coordinates."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.6.1-7"
            readingIds := ["R.JA.ACTS6.MINORITY_EMPOWERMENT_SAFEGUARDING"]
            role :=
              "The neglected widows in the daily distribution give a concrete example of a provision rule failing particular recipients, the distinction tested by the personal floor."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every assignment of four truth values, the finite witness set contains an ethical world in which common ground, contingency, a non-fungible floor and same-person redress have precisely the assigned values."
      boundaryNote :=
        "A common ground sustains the outcome in both circumstances. Contingency compares their histories. The floor tests permitted allocations, and redress compares each person's repair with that person's loss."
      flipsUnderReadings := [] }

  /- Physics and cosmology -/
  , { id := "K.PHY.013"
      domain := .physicsAndCosmology
      title := "Two successive scale samples recover Λ on the expanding de Sitter branch"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibCosmologyFLRWBridge.recover_lambda_from_samples
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.DESI.BAO.2025"
            readingIds :=
              ["R.EMPX.DESI.DYNAMICAL_DARK_ENERGY_SIGNAL",
               "R.EMPX.DESI.SYSTEMATICS_CONSERVATIVE_HOLD"]
            role :=
              "Baryon acoustic oscillations constrain distance as a function of redshift. The competing readings motivate testing a constant Λ against time-varying dark energy."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.PLANCK.2018"
            readingIds := ["R.EMP.PLANCK.FINITE_LAMBDA_CDM"]
            role :=
              "Planck estimates expansion parameters by fitting microwave-background data in flat ΛCDM. The recurrence isolates the constant-Λ vacuum case."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.PS.19.1-4"
            readingIds := ["R.OT.PS.19.1-4.COSMIC_WITNESS"]
            role :=
              "The psalm reads the visible heavens as testimony to glory. The scale calculation asks what numerical information about expansion can be recovered from a pair of observations."
            kind := .thematicParallel } ]
      formalStatement :=
        "Fix a positive speed of light c, sampling interval Δ, cosmological constant Λ and initial scale x. If the positive sequence u solves the expanding de Sitter recurrence starting at x, then 3 (ln(u(n+1)/u(n)) / (Δ c))² = Λ for every natural n."
      boundaryNote :=
        "The ratio is exact because each step multiplies the scale by exp(c Δ √(Λ/3)). Inferring Λ from survey data also requires an observational model."
      flipsUnderReadings := ["R.EMPX.DESI.DYNAMICAL_DARK_ENERGY_SIGNAL"] }

  , { id := "K.PHY.014"
      domain := .physicsAndCosmology
      title := "Positive Hubble expansion bounds lookback under the strong energy condition"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibCosmologyFLRWBridge.lookback_bound_of_strong
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.PLANCK.2018"
            readingIds :=
              ["R.EMP.PLANCK.FINITE_LAMBDA_CDM",
               "R.EMP.PLANCK.PRE_BIG_BANG_OPEN"]
            role :=
              "Places observational age estimates in a fitted expansion history. Applying this bound to such a history requires checking its Λ and fluid hypotheses."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISX.BASIL.HEX"
            readingIds := ["R.HISX.BASIL.HEX.BEGINNING_OF_TIME"]
            role :=
              "Basil interprets creation as the beginning of time itself. A bound on elapsed time within one solution has a narrower scope."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.GEN.1.1-3"
            readingIds :=
              ["R.OT.GEN.1.1-3.EX_NIHILO",
               "R.OT.GEN.1.1-3.ORDERING"]
            role :=
              "The two readings distinguish an absolute beginning from the ordering of an already present deep. Neither identifies the sign of Λ or a fluid energy condition."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let an FLRW geometry and fluid solve the Friedmann equations with light speed c, Λ ≤ 0 and G > 0. If the fluid satisfies the strong energy condition for c throughout the model interval and H(t₀) > 0 at a time t₀ in it, then t₀ − t < 1/H(t₀) for every t in that interval."
      boundaryNote :=
        "The sign of Λ and the fluid condition give deceleration over the interval. The conclusion bounds elapsed cosmic time within that solution."
      flipsUnderReadings := [] }

  , { id := "K.PHY.015"
      domain := .physicsAndCosmology
      title := "Positive averages on every past segment can coexist with unbounded proper time"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.DeepReality.BGVGeodesicIncompleteness.static_extension_counterexample
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BGV.2003"
            readingIds :=
              ["R.EMP.BGV.BOUNDARY",
               "R.EMP.BGV.QUANTUM_BOUNCE"]
            role :=
              "Supplies the average-expansion criterion for a finite past geodesic length. The example tests how that criterion behaves as the starting point recedes."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.BGV_PAST_BOUNDARY"
            readingIds := ["R.PREMX.PHYS.BGV_FINITE_PAST_BOUNDARY"]
            role :=
              "Its bound assumes one positive lower bound h for the averages. The static extension displays the difference between that premise and positivity on each segment."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.HEB.11.1-3"
            readingIds :=
              ["R.ER.HEB11.GROUNDED_TRUST_EX_NIHILO",
               "R.ER.HEB11.INTELLIGIBLE_SUBSTRATE"]
            role :=
              "Both readings address the unseen origin of what is visible. The counterexample tests what expansion observed along a path can determine about its past."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.WP.ECCL.3.1-15"
            readingIds := ["R.OTWP.ECCL3.EPISTEMIC_HIDDENNESS_LIMIT"]
            role :=
              "Ecclesiastes distinguishes observing appointed times from comprehending divine work from beginning to end. The static extension tests what positive expansion measured on finite segments says about the whole past."
            kind := .thematicParallel } ]
      formalStatement :=
        "In the static-then-expanding scale factor with momentum one, fix any endpoint t > 0. Proper time from s to t is unbounded over starts s < t, yet the average expansion from s to t is strictly positive for every s ≤ 0."
      boundaryNote :=
        "The static past permits arbitrarily long segments. Each includes the expanding portion after zero, whose contribution gives positivity without a common positive lower bound on the averages."
      flipsUnderReadings := ["R.PREMX.PHYS.BGV_FINITE_PAST_BOUNDARY"] }

  , { id := "K.PHY.016"
      domain := .physicsAndCosmology
      title := "Negative initial expansion gives a strict affine-length bound"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.GeneralRelativityCausalStructure.finite_affine_parameter_focusing
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BGV.2003"
            readingIds := ["R.EMP.BGV.BOUNDARY"]
            role :=
              "Provides a second geometric length criterion. Borde, Guth and Vilenkin use average expansion along a geodesic, while this focusing estimate uses a differential inequality for a congruence."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Suppose c > 0, L ≥ 0 and θ(0) = θ₀ < 0. If θ is continuous on [0,L], differentiable in its interior and satisfies θ′(t) ≤ −c θ(t)² throughout that interior, then L < 1/(c |θ₀|)."
      boundaryNote :=
        "The estimate concerns regularity of the scalar expansion through the endpoint L. Applying it to a spacetime congruence requires deriving the differential inequality for that congruence."
      flipsUnderReadings := [] }

  , { id := "K.PHY.017"
      domain := .physicsAndCosmology
      title := "There is no translation-invariant probability measure on the real line"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.MeasureTheoreticFineTuning.no_translationInvariant_probability_real
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.FINE_TUNING_MEASURE_PROBLEM"
            readingIds :=
              ["R.PREMX.PHYS.UNIFORM_PARAMETER_MEASURE",
               "R.PREMX.PHYS.OBSERVER_WEIGHTED_SELECTION_MEASURE"]
            role :=
              "Its uniform calibration specifies a bounded window, while observer weighting specifies a selection rule. Either choice adds structure to the parameter prior."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
            readingIds :=
              ["R.EMPX.ADAMS.CONSTRAINED_HABITABILITY_WINDOW",
               "R.EMPX.ADAMS.MULTIPARAMETER_COMPENSATION"]
            role :=
              "Astrophysical calculations identify viable ranges of constants. Assigning a probability to such a range calls for a measure on the parameter space."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HISX.PLATO.TIMAEUS"
            readingIds := ["R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT"]
            role :=
              "The Timaeus explains cosmic order through the maker's goodness. Interpreting such order as statistically rare would also require a probability distribution."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every probability measure on the real line with its Borel sets, invariance under all additive translations fails."
      boundaryNote :=
        "The parameter ranges over the whole real line. Translating half-open unit intervals gives a countable partition whose equal masses cannot sum to one."
      flipsUnderReadings := ["R.PREMX.PHYS.UNIFORM_PARAMETER_MEASURE"] }

  , { id := "K.PHY.018"
      domain := .physicsAndCosmology
      title := "Every Lorentz transformation preserves the signed interval"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibRelativityCausalityBridge.interval_lorentz
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.SPACETIME_FOLIATION_ETERNITY"
            readingIds :=
              ["R.PREMX.PHYS.ATEMPORAL_ETERNITY",
               "R.PREMX.PHYS.PREFERRED_COSMIC_FOLIATION"]
            role :=
              "Separates the invariant geometry from the choice of a preferred slicing. Both readings can use the same interval calculation."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.WP.PS.90.1-12"
            readingIds := ["R.OTWP.PS90.FINITUDE_GROUNDS_WISDOM"]
            role :=
              "The psalm compares mortal days with divine eternity. The interval formula supplies a geometric meaning of elapsed separation when interpreting language about time."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every spatial dimension d, Lorentz transformation Λ and pair of Lorentz vectors p and q, the signed squared interval between the coordinates of Λp and Λq equals the interval between the coordinates of p and q."
      boundaryNote :=
        "The coordinate convention subtracts squared temporal separation from squared spatial distance. The equality holds for the full Lorentz group, including transformations that reverse time orientation."
      flipsUnderReadings := [] }

  , { id := "K.PHY.019"
      domain := .physicsAndCosmology
      title := "Time and space translation symmetries conserve energy and directional momentum"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibClassicalMechanicsBridge.noether_conservation
      dependsOn := ["K.PHY.005"]
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
            readingIds :=
              ["R.PREMX.PHYS.CLOSED_CONSERVATION_ONLY",
               "R.PREMX.PHYS.OPEN_SYSTEM_PROVIDENTIAL_COUPLING"]
            role :=
              "Distinguishes the autonomous variational system from a subsystem that exchanges energy with an external driver."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.ALGHAZALI.TAHAFUT"
            readingIds := ["R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES"]
            role :=
              "Al-Ghazali questions whether observed regular conjunction entails necessity. Here conservation follows conditionally from specified dynamics and an exact symmetry."
            kind := .thematicParallel } ]
      formalStatement :=
        "Fix a smooth autonomous Lagrangian L on position and velocity in a real normed vector space. For any time origin and twice-differentiable trajectory q on which the corresponding Euler-Lagrange operator vanishes identically, suppose L(x+s w,v) = L(x,v) for every x, v and real s. Both p(t)(q′(t)) − L(q(t),q′(t)) and p(t)(w) are then constant in time, where p is the canonical momentum."
      boundaryNote :=
        "Autonomy supplies the time-translation symmetry. Invariance along the fixed direction w supplies conservation of the momentum paired with that direction."
      flipsUnderReadings := [] }

  , { id := "K.PHY.020"
      domain := .physicsAndCosmology
      title := "The tilted quartic potential is nonincreasing along its gradient flow"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.ContinuousLyapunovDynamics.energy_antitone
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BERUT.2012"
            readingIds := []
            role :=
              "The optical double well provides a physical example of a bistable potential. Its driven, thermally fluctuating bead requires different dynamics from this fixed-field gradient flow."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.CONSERVATION_OPEN_PROVIDENCE"
            readingIds := ["R.PREMX.PHYS.OPEN_SYSTEM_PROVIDENTIAL_COUPLING"]
            role :=
              "Distinguishes energy conserved by autonomous variational dynamics from energy that dissipates along a specified evolution. Here dissipation is built into the negative gradient."
            kind := .formalPremise } ]
      formalStatement :=
        "For fixed real h, let x be an integral curve on the real line satisfying x′(t) = −(x(t)³ − x(t) − h) at every time. Then V(h,x(t)) is nonincreasing in t for V(h,z) = z⁴/4 − z²/2 − h z."
      boundaryNote :=
        "The time derivative of V along the curve is the negative square of its slope. At a stationary point that derivative vanishes."
      flipsUnderReadings := [] }

  , { id := "K.PHY.021"
      domain := .physicsAndCosmology
      title := "Squared spectral amplitudes of a unit vector form a probability law"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.MathlibSpectralTheoremQuantumBridge.bornWeight_isProbabilityOn
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
            readingIds :=
              ["R.PREMX.PHYS.BORN_TUR_DISSIPATION_BOUND",
               "R.PREMX.PHYS.BORN_FUNDAMENTAL_VS_EMERGENT"]
            role :=
              "Uses Born weights to construct measurement-path probabilities and distinguishes interpretations of those weights. The theorem supplies their normalization for a unit vector."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
            readingIds := ["R.EMPX.KIRCHMAIR.CONTEXTUALITY_NO_CLONING"]
            role :=
              "The contextuality experiment compares outcomes in different measurement contexts. The normalization here is for one chosen observable and eigenbasis."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let A be a symmetric linear endomorphism of a finite-dimensional complex inner product space and let ψ have norm one. Across the orthonormal eigenbasis chosen for A, the squared magnitudes of the inner products with ψ are nonnegative and sum to one."
      boundaryNote :=
        "The outcomes index eigenvectors. When an eigenvalue is degenerate, several of these indices can carry the same eigenvalue."
      flipsUnderReadings := [] }

  , { id := "K.PHY.022"
      domain := .physicsAndCosmology
      title := "A specified commutator moment bounds the product of two standard deviations"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibQuantumMechanicsBridge.uncertainty_of_commutator_moment
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.TUR.2015"
            readingIds := []
            role :=
              "The cited precision bounds concern currents and dissipation in stochastic and quantum processes. The bound here uses the commutator of two observables in one state."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
            readingIds := ["R.PREMX.PHYS.BORN_TUR_DISSIPATION_BOUND"]
            role :=
              "The measured-work framework specifies a path random variable whose fluctuations have thermodynamic significance. Applying an observable variance to that setting requires a measurement model."
            kind := .formalPremise } ]
      formalStatement :=
        "For two observables A and B in a density state ρ on a finite basis with decidable equality, assume the moment of their commutator is i ℏ c for a real c. Then √Varρ(A) √Varρ(B) ≥ ℏ |c|/2."
      boundaryNote :=
        "The parameter c comes from the expectation of the commutator in this state. The hypothesis requires that moment identity, with no operator identity relating the commutator to the identity matrix."
      flipsUnderReadings := [] }

  , { id := "K.PHY.023"
      domain := .physicsAndCosmology
      title := "Local outcome probabilities are invariant under a change of remote measurement"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.QuantumInfoEntanglementMeasurementBridge.product_measure_no_signaling
      dependsOn := ["K.PHY.008"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BELL.2015"
            readingIds :=
              ["R.EMP.BELL.NONLOCAL_CORRELATION",
               "R.EMP.BELL.ONTOLOGY_UNDERDETERMINED"]
            role :=
              "The Bell experiment tests joint correlations across separated measurement stations. This theorem constrains what either station's marginal can reveal about the remote choice."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Fix a state on two finite quantum systems with decidable equality on their basis indices. For any two finite-outcome measurements on each system, the marginal probability of every fixed left outcome is the same with either right measurement. The marginal for every fixed right outcome is likewise the same with either left measurement."
      boundaryNote :=
        "Each joint measurement is the product of the specified local positive operator-valued measures. The marginal sums over every outcome on the remote side."
      flipsUnderReadings := [] }

  , { id := "K.PHY.024"
      domain := .physicsAndCosmology
      title := "Erasing a Gibbs bit has an exact heat threshold even for unequal energy levels"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Groundings.PhyslibStatisticalMechanicsBridge.gibbsBit_erasure
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.LANDAUER.1961"
            readingIds := []
            role :=
              "Relates erasure of logical information to heat released into a bath, fixing the physical interpretation of the reset."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.BERUT.2012"
            readingIds := []
            role :=
              "The optical double-well experiment measures mean heat during one-bit erasure as the driving time varies. It supplies an experimental reference for the fair-bit limit."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.PHYS.THERMODYNAMIC_ERASURE_COST"
            readingIds := ["R.PREMX.PHYS.LANDAUER_HEAT_FLOOR"]
            role :=
              "Uses the initial information content to set the cost of reset. Gibbs weights determine that content in this two-level ensemble."
            kind := .formalPremise } ]
      formalStatement :=
        "At temperature T > 0 with Boltzmann constant kB, take any real energy levels E₀, E₁ and bath heat Q. Start with their two-state Gibbs law p and apply the reset channel. Total isothermal entropy change is nonnegative exactly when Q ≥ T S, where S is the ensemble's thermodynamic entropy at T. At Q = T S the change is zero."
      boundaryNote :=
        "The reset sends the normalized input to a single bit value. The bath contributes Q/T, and the initial ensemble entropy depends on both energy levels."
      flipsUnderReadings := [] }

  , { id := "K.PHY.025"
      domain := .physicsAndCosmology
      title := "Mean work exceeds ΔF exactly when some positive-mass path has work different from ΔF"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.DeepReality.NonEquilibriumFluctuationTheorems.second_law_strict_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.BORN_RULE_QUANTUM_WORK_TUR"
            readingIds := ["R.PREMX.PHYS.BORN_TUR_DISSIPATION_BOUND"]
            role := "Two-point measured quantum work gives a setting for the Jarzynski identity assumed here."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.TUR.2015"
            readingIds := []
            role :=
              "The current-precision result studies fluctuations at a dissipation cost. Here strictness is decided by work values on the support of a finite path law."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let p be a probability law on a finite set of paths, W their real work values, β > 0 and ΔF a real free-energy difference. If the p-mean of exp(−β(W − ΔF)) is one, then ΔF < Eₚ[W] exactly when some path of positive probability has W ≠ ΔF."
      boundaryNote :=
        "The Jarzynski hypothesis fixes the exponential mean on the chosen path law. A discrepancy in W matters only on a path with positive probability."
      flipsUnderReadings := [] }

  , { id := "K.PHY.026"
      domain := .physicsAndCosmology
      title := "Different quartic interactions can yield the same limiting Hamiltonian"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.DeepReality.RenormalizationAndMultiscaleEmergence.Quartic.multiple_realizability
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.PHYSICAL_CLOSURE_VS_OPENNESS"
            readingIds :=
              ["R.PREMX.PHYS.STRICT_MICROPHYSICAL_CLOSURE",
               "R.PREMX.PHYS.MACRO_CAUSAL_EMERGENCE_OPEN"]
            role :=
              "Both readings can accommodate different microscopic interactions with one limiting law. Deciding causal closure would require an additional causal criterion."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.MATH.STRUCTURAL_REALISM_VS_NOMINALISM"
            readingIds := ["R.PREMX.MATH.LAYERED_STRUCTURAL_REALISM"]
            role :=
              "The common limiting function supplies an explicit example of structure retained when microscopic distinctions disappear."
            kind := .formalPremise } ]
      formalStatement :=
        "Fix a real quadratic coupling r and distinct real quartic couplings u and w. After every finite number of renormalization steps their Hamiltonian functions are different, yet both sequences converge pointwise to the Hamiltonian with couplings (r,0)."
      boundaryNote :=
        "Each step keeps r and halves the quartic coupling. At field value one the quartic terms still distinguish the functions at every finite step."
      flipsUnderReadings := [] }

  /- Mathematics and information -/
  , { id := "K.MAT.025"
      domain := .mathematicsAndInformation
      title := "Binary length weights form a probability law exactly at Kraft sum one"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Interop.AlgorithmicInformationAndMDL.codingPrior_isProbabilityOn_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role :=
              "Specifies the dyadic coding prior used by minimum description length. A code with unused Kraft mass yields total weight below one."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.KOLMOGOROV.1965"
            readingIds := []
            role :=
              "Provides the program-description setting in which lengths measure complexity. The present normalization test takes a specified finite list of words."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Given a list of distinct binary words, assigning each word of length k the weight 2⁻ᵏ defines a probability law on the set of listed words if and only if the sum of those weights over the list equals one."
      boundaryNote :=
        "Distinctness allows the list sum to count each word once. Saturation is the normalization condition even when no decoding property has been assumed."
      flipsUnderReadings := [] }

  , { id := "K.MAT.026"
      domain := .mathematicsAndInformation
      title := "Average binary length is at least source entropy under the Kraft bound"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.ShannonSourceChannelSeparation.source_coding_lower_bound
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role := "Supplies the entropy and average code-length quantities that the inequality compares."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.MDL.CODE_LENGTH"
            readingIds := []
            role := "Identifies the dyadic weight attached to each bit length and the Kraft constraint on their sum."
            kind := .formalPremise } ]
      formalStatement :=
        "Let p be nonnegative and sum to one on a finite set s. For natural-number lengths ℓᵢ with Kraft sum ∑ᵢ∈s 2^(−ℓᵢ) ≤ 1, the entropy of p in bits is at most the average length ∑ᵢ∈s pᵢ ℓᵢ."
      boundaryNote :=
        "The hypothesis concerns only the proposed lengths and the conclusion bounds their mean for this source. Unique decodability is one way to obtain the Kraft bound."
      flipsUnderReadings := [] }

  , { id := "K.MAT.027"
      domain := .mathematicsAndInformation
      title := "Decoding error bounds the remaining conditional entropy"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.FanoAndChannelCapacity.fano_inequality
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role :=
              "Supplies the finite-alphabet uncertainty and channel setting for relating conditional entropy to decoding error."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.MIND.COMPRESSED_RISK_FIDELITY"
            readingIds := ["R.PREMX.MIND.POSTERIOR_SUFFICIENT_REPORTING"]
            role :=
              "Motivates treating a compressed report as the observation available for a decision. Here the decision has a specified symbol decoder and a zero-one error criterion."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.FAO.WORLDBANK.POVERTY.2024"
            readingIds := []
            role :=
              "Acute food-insecurity phases provide a finite set of labels for a reporting application. Using the bound would require a joint law of the target phase and the observations used to decode it."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let X and Y have a joint probability law on finite alphabets, with decidable equality and at least two symbols on the X side. For any decoder from Y to X with error probability e, H(X|Y) ≤ h₂(e) + e log₂(|X| − 1), where h₂ is binary entropy."
      boundaryNote :=
        "Error means that the decoded symbol differs from the input. After an error, at most |X| − 1 alternatives to the decoder's answer remain."
      flipsUnderReadings := [] }

  , { id := "K.MAT.028"
      domain := .mathematicsAndInformation
      title := "Counting microstates gives a thermodynamic entropy ceiling"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.PhyslibStatisticalMechanicsBridge.thermodynamicEntropy_bounds
      dependsOn := ["K.MAT.004"]
      sourceBindings :=
        [ { sourceId := "SRC.EMP.BEKENSTEIN.1981"
            readingIds := []
            role :=
              "Bekenstein bounds the entropy of a spatially bounded physical system using energy and radius. This finite-state ceiling uses the independently specified count N."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role :=
              "The largest Shannon entropy on N outcomes is log₂ N. Multiplication by kB ln 2 converts the bit bound into the ensemble's entropy units."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let a nonempty finite microstate space of size N have measurable singletons, and let C be a finite canonical ensemble on it. For any Boltzmann constant kB and temperature T in the model, its thermodynamic entropy lies in [0, kB ln N]."
      boundaryNote :=
        "A finite canonical ensemble here uses counting measure, zero continuous degrees of freedom and phase-space unit one. The ceiling is independent of the energy spectrum."
      flipsUnderReadings := [] }

  , { id := "K.MAT.029"
      domain := .mathematicsAndInformation
      title := "A missing positive-mass atom is exactly the obstruction to finite KL divergence"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Interop.MathlibKLDataProcessing.klDiv_eq_top_iff_missing_atom
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role :=
              "Provides point-valued probabilities for comparing hypotheses. Here the exceptional case is an event permitted by the first law and assigned zero mass by the second."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.HUME.ENQUIRY.10"
            readingIds :=
              ["R.HISX.HUME.ENQUIRY.10.PRIOR_SKEPTICISM",
               "R.HISX.HUME.ENQUIRY.10.CONDITIONAL_LIKELIHOOD"]
            role :=
              "Hume's balance of testimony against experience raises the distinction between a strong presumption and literal exclusion. The divergence criterion turns on the latter."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.1COR.15.12-28"
            readingIds := []
            role :=
              "Paul traces the consequences of ruling out resurrection. Treating such an exclusion as zero probability supplies an application of the support test."
            kind := .thematicParallel } ]
      formalStatement :=
        "Let p and q be probability laws on a finite measurable space with measurable singletons. The Kullback-Leibler divergence of their discrete measures, in the direction from p to q, is infinite if and only if there is an atom x with p(x) > 0 and q(x) = 0."
      boundaryNote :=
        "The support test is directional. A small positive q(x) and an exact zero at x have different consequences for finiteness."
      flipsUnderReadings := [] }

  , { id := "K.MAT.030"
      domain := .mathematicsAndInformation
      title := "Discarding a subsystem and measuring the rest bounds distinguishability"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.QuantumInfoEntropyDPIBridge.reduced_measurement_KL_le
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
            readingIds := ["R.EMPX.ZUREK.DECOHERENCE_APPEARANCE_LIMIT"]
            role :=
              "Environmental records motivate distinguishing information accessible in a subsystem from information carried by the joint state."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.MIND.COMPRESSED_RISK_FIDELITY"
            readingIds := ["R.PREMX.MIND.POSTERIOR_SUFFICIENT_REPORTING"]
            role :=
              "Asks what a restricted report retains of an underlying distinction. In this theorem the report is a measurement outcome and the comparison uses relative entropy."
            kind := .formalPremise } ]
      formalStatement :=
        "For any two density states on a product S × E and any positive operator-valued measurement on S with outcomes T, take S, E and T finite with decidable equality. The extended KL divergence in bits of the two measured laws after tracing out E, multiplied by ln 2, is at most the quantum relative entropy of the original joint states."
      boundaryNote :=
        "The same subsystem is discarded and the same measurement applied to both states. The divergence takes extended nonnegative values, so the comparison also covers missing support."
      flipsUnderReadings := [] }

  , { id := "K.MAT.031"
      domain := .mathematicsAndInformation
      title := "Variational free energy bounds the surprisal of the evidence"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.ActiveInferenceAndFreeEnergyBound.surprisal_le_freeEnergy
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.BARSALOU.WALSH.EMBODIED"
            readingIds := []
            role :=
              "Reviews neurophysiological evidence for predictive processing. Identifying a neural quantity with the variational bound requires such empirical evidence."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREM.BAYES.CONDITIONAL"
            readingIds := ["R.PREM.EPIST.SHARP_BAYES"]
            role := "Identifies the point-valued update used to normalize the joint weights into a posterior."
            kind := .formalPremise } ]
      formalStatement :=
        "On a finite state space let q be a probability law and j a nonnegative joint weight with Z = ∑ₛ j(s) > 0. If j(s) > 0 whenever q(s) > 0, then −ln Z ≤ ∑ₛ q(s) ln(q(s)/j(s))."
      boundaryNote :=
        "The joint weights refer to a fixed observation. Normalizing them by Z gives the posterior, and the gap in this inequality is the KL divergence from q to that posterior in nats."
      flipsUnderReadings := [] }

  , { id := "K.MAT.032"
      domain := .mathematicsAndInformation
      title := "Averaging posteriors over a finite measurable partition recovers the prior"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.StochasticMartingaleEpistemics.bayesian_posterior_martingale
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
            readingIds :=
              ["R.PREM.EPIST.COMMON_PRIOR_AGREEMENT",
               "R.PREM.EPIST.WASSERSTEIN_PRIOR_GAP"]
            role :=
              "Agents in the disagreement model condition their own priors on information cells. This identity gives the average for each prior separately."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.OSC.REPRODUCIBILITY.2015"
            readingIds := []
            role :=
              "The replication project distinguishes the originally significant studies from the full set examined. A conditional replication frequency must be weighted by its stratum size to enter a whole-sample frequency."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.BRYNJOLFSSON.GMYREK.AILABOR"
            readingIds := ["R.EMPX.AI_LABOR.TASK_HETEROGENEITY"]
            role :=
              "The studies distinguish productivity effects by task and experience. For a binary event such as a productivity gain, a population forecast must weight the disjoint task groups by their population shares."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For a measurable event H on a probability space, take a finite family of measurable, pairwise disjoint cells whose union is the whole space. The sum over cells of P(cell) P(H | cell) equals P(H)."
      boundaryNote :=
        "A cell of measure zero contributes zero. The sum weights the cells by their own probabilities, so identifying a favorable cell after observation does not change the prior average."
      flipsUnderReadings := [] }

  , { id := "K.MAT.033"
      domain := .mathematicsAndInformation
      title := "Conditional-expectation forecasts preserve global and earlier-event integrals"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.MathlibMeasureProbabilityMartingaleBridge.doob_rational_belief_martingale
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AUMANN_WASSERSTEIN_DISAGREEMENT"
            readingIds := ["R.PREM.EPIST.COMMON_PRIOR_AGREEMENT"]
            role :=
              "The common-prior reading uses conditional expectations of a single quantity. Here one filtration specifies the information available at each index."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.CR.JAS.4.13-17"
            readingIds := []
            role :=
              "James treats future plans as contingent. In the forecast model, specifying what is known at each time makes the distinction between an anticipated and a realized outcome precise."
            kind := .thematicParallel } ]
      formalStatement :=
        "On a probability space with a filtration indexed by a preorder, let X be an integrable real variable. Its conditional expectations form a martingale. At each index the forecast has the same integral as X, and for i ≤ j its forecast at j integrates to the same value as X on every event measurable at i."
      boundaryNote :=
        "The event in the last equality must already belong to the earlier information. Conditional expectation determines the forecast up to almost-everywhere equality."
      flipsUnderReadings := [] }

  , { id := "K.MAT.034"
      domain := .mathematicsAndInformation
      title := "Overlap of transition rows controls one-step total variation"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.StochasticProcessesMarkovErgodicity.dobrushin_contraction
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.PHYS.ARROW_OF_TIME_PAST_HYPOTHESIS"
            readingIds := ["R.PREMX.PHYS.PAST_HYPOTHESIS_LOW_ENTROPY"]
            role :=
              "Studies mixing through stochastic updates and the entropy of a single distribution. Row overlap here controls a different quantity, the distance between two updated distributions."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.TUR.2015"
            readingIds := []
            role :=
              "The steady-state jump-network studies supply examples of stochastic dynamics. A numerical contraction factor for a sampled transition would require a bound on its row overlaps."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Let P be a stochastic matrix on n finite states and ε a real lower bound for the sum of the pointwise minima of every pair of rows. For any two nonnegative unit-mass laws μ and ν, their total variation distance after one step of P is at most (1 − ε) times their initial distance."
      boundaryNote :=
        "Both initial laws undergo the same transition. A positive uniform overlap gives a factor below one, while ε = 0 yields the nonexpansion bound."
      flipsUnderReadings := [] }

  , { id := "K.MAT.035"
      domain := .mathematicsAndInformation
      title := "Baseline adjustment identifies an intervention when every populated stratum has overlap"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.CausalDoCalculusAndIdentifiability.OrderedModel.backdoor_adjustment
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.CAUSAL_DAG_ACYCLICITY_PROVENANCE"
            readingIds := ["R.PREMX.MATH.ACYCLIC_RANKED_PROVENANCE"]
            role :=
              "Supplies the ordering of upstream and downstream variables. Adjustment additionally uses independent outcome noise and treatment overlap."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007"
            readingIds := ["R.EMPX.HOWDENCHAPMAN.MATERIAL_HOUSING_CAUSAL"]
            role :=
              "The cluster-randomized insulation study gives a concrete assignment mechanism for a housing intervention. The model makes the assignment and outcome-noise assumptions explicit."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.DIAMOND.RENTCONTROL.2019"
            readingIds := ["R.EMPX.DIAMOND.INCUMBENT_VERSUS_SUPPLY_TRADEOFF"]
            role :=
              "The policy cutoff identifies different treatment exposures. Using stratum adjustment for the same question would require treated and comparison observations in the relevant strata."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "In the finite ordered causal model, upstream noise determines baseline Z and treatment X, and independent residual noise enters the outcome Y. Fix x and y. If every z with positive baseline mass has positive joint mass at (z,x), then the probability of Y=y under do(X=x) equals the sum over z of P(Y=y | Z=z,X=x) P(Z=z)."
      boundaryNote :=
        "The model allows a direct baseline effect on the outcome as well as the mediated effect. The sum only needs a treatment-specific conditional in strata with positive baseline weight."
      flipsUnderReadings := [] }

  , { id := "K.MAT.036"
      domain := .mathematicsAndInformation
      title := "Matching an entire observational table leaves the intervention risk open without overlap"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Interop.CausalDoCalculusAndIdentifiability.Examples.nonidentifiable_without_overlap
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.AUERSPERG.DIVORCE.2019"
            readingIds :=
              ["R.EMPX.AUERSPERG.DIVORCE_RISK_SIGNAL",
               "R.EMPX.AUERSPERG.CONFLICT_SAFETY_MODERATION"]
            role :=
              "The observational studies stratify the question of separation by prior family conflict. Comparing outcomes under both exposures in a stratum requires a design that identifies the missing comparison."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.JA.JOHN.9.1-7"
            readingIds := ["R.JA.JOHN9.ANTI_RETRIBUTION_RESTORATIVE"]
            role :=
              "The episode challenges an inference from an observed disability to either proposed cause. It illustrates the question of causal identification without supplying the model's probabilities."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
            readingIds := []
            role :=
              "The source distinguishes reported prosociality, observed behavior and costly practices. Their observational association alone leaves the effect of changing a practice open."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
            readingIds := ["R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT"]
            role :=
              "The conflict and attachment studies identify prior family conditions relevant to outcomes. With a baseline of that kind, a treatment absent from a populated stratum leaves an unobserved comparison."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "The two specified Boolean models have equal joint probabilities for every baseline, treatment and outcome triple. The first lacks overlap for treatment true. Setting treatment to true gives probability one of outcome true in the first model and one half in the second."
      boundaryNote :=
        "Observed treatment equals baseline in both models. The first outcome copies the treatment and the second copies the baseline, so the intervention distinguishes rules that agree on the observed diagonal."
      flipsUnderReadings := [] }

  , { id := "K.MAT.037"
      domain := .mathematicsAndInformation
      title := "Two regular languages can fit a finite corpus and disagree on every designated new tree"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Groundings.CslibFormalLanguagesAndAutomataBridge.regular_sample_underdetermination
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.BEZAE"
            readingIds := ["R.HISX.BEZAE.BILINGUAL_VARIANT"]
            role :=
              "The Greek and Latin columns attest a local textual form. Such observations can constrain how specified strings are labeled while leaving other strings unobserved."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.ALEXANDRINUS"
            readingIds := ["R.HISX.ALEXANDRINUS.LONG_ENDING"]
            role :=
              "The copied ending of Mark gives a positive attestation in a particular witness. The language construction distinguishes fitting such positive data from fixing all continuations."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
            readingIds := ["R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"]
            role :=
              "Documents distinct predictive rules fitting the same benchmark behavior. The theorem constructs two explicit regular-language alternatives on a consistent sample."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.HIS.P52"
            readingIds := []
            role :=
              "P52 preserves portions of a few lines of John. Its fragmentary state illustrates why a string missing from the observations need not bear a negative label."
            kind := .thematicParallel } ]
      formalStatement :=
        "For any finite corpus of Boolean-labeled syntax trees and any vocabulary item v, the labels are consistent exactly when two regular languages of postfix tokens fit every sample and, for every natural k, the designated new tree built from v at index k has an encoding in the first language and outside the second."
      boundaryNote :=
        "Consistency assigns only one label to each observed tree. The designated trees are left-branching spines with more leaves than any sample, and both languages use the same postfix encoding."
      flipsUnderReadings := [] }

  , { id := "K.MAT.038"
      domain := .mathematicsAndInformation
      title := "Every uniformly computable table of Boolean checkers omits a computable checker"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.MathlibComputabilityHaltingBridge.computable_checker_omitted
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.NIST.ABOUZAID.GOVERNANCE"
            readingIds := ["R.EMPX.ABOUZAID.REFEREE_VERSUS_KERNEL"]
            role :=
              "Distinguishes the coverage of different proof-audit procedures. The omitted checker construction concerns the narrower case of a single computable evaluator for a table of tests."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.MIND.DECEPTIVE_ALIGNMENT_OVERSIGHT"
            readingIds := ["R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE"]
            role :=
              "Examines coverage limits for an inspection regime. Here even a table with infinitely many rows omits a test when the whole table is computable."
            kind := .formalPremise } ]
      formalStatement :=
        "For any jointly computable Boolean table indexed in both coordinates by partial-recursive program codes, there is a total computable Boolean test on codes that differs as a function from every row."
      boundaryNote :=
        "On input c the diagonal test negates the table's answer at (c,c). Each row therefore has its own explicit point of disagreement."
      flipsUnderReadings := [] }

  , { id := "K.MAT.039"
      domain := .mathematicsAndInformation
      title := "A certificate that entails internal consistency cannot be a theorem of the algebra"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Interop.FixedPointSelfReferenceAndLimits.DiagonalProvability.no_self_certifying_auditor
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
            readingIds := ["R.PREMX.MATH.TRUTH_TRANSCENDS_SYNTAX"]
            role :=
              "Separates proof internal to a system from its external assessment. The certificate here would have to cover the system's own instance at falsity."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.JA.ACTS.17.11"
            readingIds := ["R.JA.ACTS17.BEREAN_EVIDENTIARY_SCRUTINY"]
            role :=
              "The Bereans check a message against a text outside the speaker's testimony. The algebraic obstruction likewise turns on requiring a certificate internal to the system under review."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a nontrivial Heyting algebra with diagonal provability operator □, if a certificate c entails the internal reflection instance □⊥ → ⊥, then c differs from ⊤."
      boundaryNote :=
        "The operator satisfies □⊤ = ⊤, □(p → q) ≤ (□p → □q) and □p ≤ □□p. For each p there is a guarded fixed point g = (□g → p). Top represents theoremhood in this algebra."
      flipsUnderReadings := [] }

  , { id := "K.MAT.040"
      domain := .mathematicsAndInformation
      title := "A recursively enumerable arithmetic theory can leave standard truth unproved"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.FoundationGodelIncompletenessBridge.exists_truth_without_proof
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.MATH.GODEL_TARSKI_INCOMPLETENESS"
            readingIds :=
              ["R.PREMX.MATH.TRUTH_TRANSCENDS_SYNTAX",
               "R.PREMX.MATH.FORMALIST_SYNTAX_SCOPE"]
            role :=
              "The standard-model reading counts truth in the natural numbers. Restricting the criterion to derivability in T changes which sentences count as established."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.WP.JOB.28.12-28"
            readingIds := ["R.OTWP.JOB28.EPISTEMIC_HUMILITY_WISDOM"]
            role :=
              "Job distinguishes the search for wisdom from what human inquiry can bring to light. This is a textual comparison for the limits of a specified means of access."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.1COR.13.1-11"
            readingIds := ["R.PAUL.1COR.13.1-11.PARTIAL_KNOWLEDGE"]
            role :=
              "Paul describes present knowledge as partial. The precise limitation here attaches to formal provability in T."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every recursively enumerable arithmetic theory T at least as strong as R₀ and sound for Σ₁ sentences, some arithmetic sentence holds in the standard natural numbers and has no proof in T."
      boundaryNote :=
        "Soundness is required at the stated level of the arithmetic hierarchy. The conclusion concerns provability in this particular T and truth in the designated standard structure."
      flipsUnderReadings := ["R.PREMX.MATH.FORMALIST_SYNTAX_SCOPE"] }

  , { id := "K.MAT.041"
      domain := .mathematicsAndInformation
      title := "Coherent correction restores both amplitudes after any single bit flip"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.QuantumErrorCorrectionAndStabilizers.coherent_single_error_recovery
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
            readingIds := ["R.EMPX.KIRCHMAIR.CONTEXTUALITY_NO_CLONING"]
            role :=
              "The no-cloning result clarifies the encoding. A superposition is mapped into the span of the two repetition words, preserving amplitudes without producing three copies of the unknown state."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.SHANNON.1948"
            readingIds := []
            role :=
              "Information transmission in the presence of noise motivates the use of redundant coordinates. The error class proved correctable here is a single bit flip."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Encode any complex amplitude function on one bit in the three-bit repetition code and flip any one of its three sites. With the syndrome register initialized to zero, extracting the syndrome and applying the controlled correction gives exactly the original encoded vector with the flipped site's syndrome column in the register."
      boundaryNote :=
        "The input vector need not be normalized. The error is one specified bit flip, and the final vector equality preserves its relative phase as well as its basis amplitudes."
      flipsUnderReadings := [] }

  , { id := "K.MAT.042"
      domain := .mathematicsAndInformation
      title := "The additive identification protocol has a perfect transcript simulator"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs.Identification.perfect_zero_knowledge
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.H1.PROVENANCE_LIKELIHOOD"
            readingIds := ["R.PREM.H1.PROVENANCE_NEUTRAL"]
            role :=
              "Identifies equality of observation likelihoods as neutral evidence about provenance. Here all transcript-event probabilities agree for honest generation and simulation at a valid public value."
            kind := .formalPremise }
        , { sourceId := "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
            readingIds := ["R.PREMX.GOV.PURE_DP_FORGIVING_AUDIT"]
            role :=
              "Provides a distinct privacy criterion for audit releases. Perfect simulation in this protocol is an exact equality of transcript laws for a fixed public input."
            kind := .formalPremise } ]
      formalStatement :=
        "For a homomorphism f from a finite additive commutative group G to an additive commutative group H with decidable equality, take any public value x and witness w with f(w)=x. Every real-valued transcript test has the same expectation for the honest protocol and the witness-free simulator, using a uniform Boolean challenge and uniform coins in G."
      boundaryNote :=
        "The simulator receives x, the challenge and fresh coins. Equality covers every test of the resulting public transcript under the specified sampling rule."
      flipsUnderReadings := [] }

  /- Personhood and redress -/
  , { id := "K.PER.025"
      domain := .personhoodAndRedress
      title := "Physical projection can erase a distinction between moral bearers"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Interop.CategoryTheoreticWorldviewFunctors.Standing.no_physical_reconstruction
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.RIVAL.REDUCTIVE_PHYSICALISM"
            readingIds := ["R.PREM.RIVAL.PHYSICALIST_CLOSURE"]
            role :=
              "Raises the question of what physical description recovers. The result tests recovery through the particular forgetful functor used for these bearer objects."
            kind := .formalPremise }
        , { sourceId := "SRC.HISX.PALI.ANATTALAKKHANA"
            readingIds := ["R.HISX.PALI.ANATTALAKKHANA.AGGREGATES"]
            role :=
              "The discourse examines whether each aggregate can be identified with the self. It supplies a distinct account of what the proposed reconstruction would have to identify."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.GEN.2.7"
            readingIds := ["R.OT.GEN.2.7.LIVING_BEING"]
            role :=
              "The dust-and-breath account identifies the human as an embodied living being. The reconstruction question asks which further relations a description of physical process retains."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.PAUL.GAL.6.1-10"
            readingIds := ["R.PAUL.GAL.6.1-10.CARE_AND_RESPONSIBILITY"]
            role :=
              "The passage distinguishes carrying one another's burdens from each person's responsibility. Such directed obligations are part of the structure forgotten in the model."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every functor R from physical processes to personal moral bearers, some bearer A fails to be isomorphic to the result of projecting A to its physical process and applying R."
      boundaryNote :=
        "The categories admit communities with reciprocal and unilateral obligations that have the same physical projection. Objectwise recovery up to isomorphism would have to distinguish those communities."
      flipsUnderReadings := [] }

  , { id := "K.PER.026"
      domain := .personhoodAndRedress
      title := "Subjects with identical public traces can differ in standing"
      verdictKind := .countermodelBoundary
      leanDeclaration := ``DDF.Groundings.CslibTransitionSystemsAndProcessBridge.no_trace_standing_test
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.AI_PUBLIC_PERFORMANCE_OPEN_STANDING"
            readingIds :=
              ["R.PREM.AI.OPEN_STANDING",
               "R.PREM.AI.BEHAVIORAL_SUFFICIENCY"]
            role :=
              "Specifies the dispute over a public behavioral criterion for standing. Behavioral sufficiency would exclude the two subjects with identical traces and different standing."
            kind := .formalPremise }
        , { sourceId := "SRC.EMPX.BODIEN.CMD.2024"
            readingIds := ["R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"]
            role :=
              "Covert command following in behaviorally unresponsive patients bears on the choice of observable indicators. The formal witness uses equality of complete trace sets."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMPX.SCHNELL.EFSA.WELFARE"
            readingIds := ["R.EMPX.SCHNELL.PRECAUTIONARY_SENTIENCE_GRADING"]
            role :=
              "Animal welfare assessments grade indirect evidence of sentience. They illustrate the practical difference between available behavioral evidence and the status being assessed."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.1SAM.16.7"
            readingIds := ["R.OTTH.1SAM.16.7.DISCERNMENT"]
            role :=
              "The instruction to Samuel separates judgment from outward appearance and discernment of the heart. The model specifies exactly what an outward report contains."
            kind := .thematicParallel } ]
      formalStatement :=
        "No predicate of the initial public trace set characterizes standing for every modeled subject with natural-number inputs, states, reports and worlds and Boolean actions, even when reports distinguish reachable states and a direct obligation is owed to the subject at a reachable state exactly when a felt quality is present there."
      boundaryNote :=
        "Standing means that such an obligation occurs on some reachable history. Two subjects can give the same public traces while a felt quality is present throughout one and absent throughout the other."
      flipsUnderReadings := ["R.PREM.AI.BEHAVIORAL_SUFFICIENCY"] }

  , { id := "K.PER.027"
      domain := .personhoodAndRedress
      title := "One directed grant leaves an outstanding debt to at least one of two bearers"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge.separate_victims_one_grant
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.OPTIMAL_TRANSPORT_BEARER_REDRESS"
            readingIds := ["R.PREMX.GOV.BEARER_PRESERVING_OT_DELAY"]
            role :=
              "Requires receipt and loss to be matched to the same bearer. Here a grant is indexed even more specifically by its purpose occasion."
            kind := .formalPremise }
        , { sourceId := "SRC.OT.TH.NEH.5.1-13"
            readingIds := ["R.OTTH.NEH.5.1-13.RESTITUTION"]
            role :=
              "The outcry identifies families and pledged property, and the public undertaking directs restitution to those affected."
            kind := .textualWitness }
        , { sourceId := "SRC.NT.SYN.LUKE.19.1-10"
            readingIds :=
              ["R.SYN.LUKE.19.1-10.PLEDGE",
               "R.SYN.LUKE.19.1-10.PRACTICE"]
            role :=
              "Zacchaeus distinguishes giving to the poor from repaying someone defrauded. Both grammatical readings preserve the identity of the recipient of restitution."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.CHRYSOSTOM.HOM"
            readingIds := ["R.HISX.CHRYSOSTOM.HOM.NEIGHBOR_IN_NEED"]
            role :=
              "Chrysostom measures the adequacy of expenditure on worship against care for a neighbor in need. This raises the question of which recipient actually received the benefit."
            kind := .thematicParallel }
        , { sourceId := "SRC.HISX.2MACC.7"
            readingIds := ["R.HISX.2MACC.7.BODILY_RESTITUTION"]
            role :=
              "The third brother expects his own hands back. This specifies both the bearer and the good at issue in his expectation of restitution."
            kind := .textualWitness } ]
      formalStatement :=
        "For bearer and good types with decidable equality, take a life history, nonnegative receipts, one grant and two occasions with distinct bearers. If a positive balance is owed on each occasion, the singleton receipt for the grant's purpose cannot settle the two-item invoice, and after crediting the grant at least one of the two balances remains positive."
      boundaryNote :=
        "The invoice counts both occasions separately. Credit goes to the grant's designated occasion, even when the amount is large enough to cover both numerical shortfalls."
      flipsUnderReadings := [] }

  , { id := "K.PER.028"
      domain := .personhoodAndRedress
      title := "No real-valued score gives absolute safety priority and rewards welfare at every level"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics.no_real_price_for_non_derogable_floors
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.HISX.BENTHAM.MILL.UTIL"
            readingIds :=
              ["R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST",
               "R.HISX.BENTHAM.MILL.UTIL.QUALITATIVE_UTILITY"]
            role :=
              "The readings distinguish a common measure of interests from qualitative rankings. A compensatory aggregate changes the priority condition tested here."
            kind := .textualWitness }
        , { sourceId := "SRC.HISX.RAWLS.TOJ"
            readingIds := ["R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED"]
            role :=
              "Rawls evaluates inequalities by their benefit to the least advantaged. His criterion supplies a distributive comparison for the model's explicitly chosen safety priority."
            kind := .textualWitness }
        , { sourceId := "SRC.EMP.INEQUALITY.RAWLS.CAPABILITY"
            readingIds := []
            role :=
              "Multidimensional poverty indicators retain deprivations obscured in aggregate income. The theorem asks the sharper question of preserving every strict safety and within-level welfare comparison."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.NT.MATT.23.23"
            readingIds := ["R.GA.MATT23.23.FIDELITY_IN_JUSTICE"]
            role :=
              "The saying calls some obligations weightier while requiring attention to the others. Giving every safety increment absolute priority is a further mathematical specification."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
            readingIds := ["R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR"]
            role :=
              "Safe and just Earth-system boundaries give concrete physical quantities on which a policy might set a floor. Treating every increment in safety as lexicographically prior is a separate policy choice."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "On outcomes consisting of real safety and real welfare, no real-valued score can rank every outcome at a higher safety level strictly above every outcome at a lower level and also increase strictly with welfare at each fixed safety level."
      boundaryNote :=
        "Two distinct welfare values at each safety level would require an ordered family of disjoint open price intervals indexed by all real safety levels. Each interval would need its own rational number."
      flipsUnderReadings := ["R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST"] }

  /- Institutions and safeguarding -/
  , { id := "K.INS.032"
      domain := .institutionsAndSafeguarding
      title := "An independent external review channel changes the unique reporting equilibrium"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.Interop.SubgamePerfectInstitutionGames.Whistleblowing.external_channel_flips_equilibrium
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.WHISTLEBLOWING.DYCK"
            readingIds := []
            role :=
              "The fraud cases document employee and external reporting channels and career costs of retaliation, giving empirical referents for the game's choices."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
            readingIds := ["R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"]
            role :=
              "Documents failures of internal reporting. The game isolates what changes when an external reviewer can make a penalty collectible."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.OT.TH.2SAM.12.1-14"
            readingIds :=
              ["R.OTTH.2SAM.12.1-14.ACCOUNTABILITY",
               "R.OTTH.2SAM.12.1-14.COMMISSION"]
            role :=
              "Nathan's confrontation of David illustrates the distinction between a rebuke authorized for one occasion and an independent route available as a matter of institutional design."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.ACTS.4.19-20"
            readingIds := ["R.JA.ACTS4.UNSILENCEABLE_CONSCIENCE_WITNESS"]
            role :=
              "The witnesses give a reason of conscience for speaking under threat. The game isolates the effect on disclosure of changing the collectible penalty."
            kind := .thematicParallel } ]
      formalStatement :=
        "For every strategy profile in the specified inquiry game, it is subgame perfect under the internal-only charter's collectible penalty on the principal exactly when it is the silence plan. With the external reviewer commissioned, it is subgame perfect exactly when it is the disclosure plan."
      boundaryNote :=
        "The two charters give collectible penalties zero and two. Silence prescribes no filing and retaliation after a filing. Disclosure prescribes filing and safeguarding. Both plans decline a challenge after a reprisal."
      flipsUnderReadings := [] }

  , { id := "K.INS.033"
      domain := .institutionsAndSafeguarding
      title := "A safe and available quorum size exists exactly when n exceeds 3f"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum.safe_available_threshold_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREMX.GOV.WITNESS_CORROBORATION_INDEPENDENCE"
            readingIds := ["R.PREMX.GOV.BYZANTINE_INDEPENDENT_QUORUM"]
            role := "Uses quorum intersection to require a member outside the fault budget in a shared set of signers."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.PAUL.2COR.13.1-5"
            readingIds := ["R.PAUL.2COR.13.1-5.RECIPROCAL_SCRUTINY"]
            role :=
              "Paul invokes two or three witnesses and turns scrutiny back on the examiners. The fault-tolerant threshold answers a different question about overlap between two groups."
            kind := .thematicParallel }
        , { sourceId := "SRC.OT.TH.EXOD.23.1-9"
            readingIds := ["R.OTTH.EXOD.23.1-9.EVIDENCE"]
            role :=
              "The prohibitions on false testimony and following a crowd identify ways reports can be corrupted. The numerical criterion takes a bound on faulty members as an input."
            kind := .thematicParallel }
        , { sourceId := "SRC.NT.JA.JOHN.5.31-47"
            readingIds := ["R.JA.JOHN5.MULTI_WITNESS_CORROBORATION"]
            role :=
              "The passage distinguishes several sources of attestation. Their evidential roles raise an additional question beyond arithmetic agreement between sets of signers."
            kind := .thematicParallel }
        , { sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
            readingIds := ["R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"]
            role :=
              "Reshare cascades can generate many visible messages from one origin. The intersection count uses distinct committee members."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "For natural numbers n and f, there exists a natural threshold q satisfying both n + f < 2q and q ≤ n − f if and only if 3f < n."
      boundaryNote :=
        "The first inequality forces two quorums of size at least q among n members to overlap in more than f members. The second leaves enough members to form a quorum when f are unavailable."
      flipsUnderReadings := [] }

  , { id := "K.INS.034"
      domain := .institutionsAndSafeguarding
      title := "Deterministic processing of a private release preserves its privacy parameters"
      verdictKind := .deductiveTheorem
      leanDeclaration := ``DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure.postProcessingImmunity
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.EMP.DWORK.2006"
            readingIds := []
            role :=
              "Supplies neighboring databases and event-probability comparison as the privacy criterion. Preimages transfer that comparison to the released summary."
            kind := .empiricalCalibration }
        , { sourceId := "SRC.PREMX.GOV.DP_CONFIDENTIAL_FORGIVING_AUDIT"
            readingIds :=
              ["R.PREMX.GOV.PURE_DP_FORGIVING_AUDIT",
               "R.PREMX.GOV.RAW_IDENTIFIED_DISCLOSURE_AUDIT"]
            role :=
              "A summary of an already private audit is eligible for post-processing. Releasing an identified filing from the underlying database changes the mechanism whose privacy must be checked."
            kind := .formalPremise }
        , { sourceId := "SRC.EMP.DISCLOSURE.DELAY"
            readingIds := []
            role :=
              "The institutional inquiry includes private survivor sessions. Publishing a statistic from such sessions would require first specifying which release satisfies the privacy premise."
            kind := .empiricalCalibration } ]
      formalStatement :=
        "Fix any neighbor relation N on databases and any real ε and δ. If mechanism M on events in output space α satisfies the (ε,δ) differential privacy inequality for N, then for every function f from α to β the processed mechanism satisfies that same inequality for N with ε and δ."
      boundaryNote :=
        "For an event B in the new output space, the processed mechanism assigns it M's value on the preimage of B under f. The function's only input is the original release."
      flipsUnderReadings := ["R.PREMX.GOV.RAW_IDENTIFIED_DISCLOSURE_AUDIT"] }

  , { id := "K.INS.035"
      domain := .institutionsAndSafeguarding
      title := "One round of sanction deters a deviation at an exact discount threshold"
      verdictKind := .exactHinge
      leanDeclaration := ``DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence.one_round_sanction_deters_iff
      dependsOn := []
      sourceBindings :=
        [ { sourceId := "SRC.PREM.FORGIVING_DP_DETERRENCE"
            readingIds := ["R.PREM.SAFE.FORGIVING_DP_AUDIT"]
            role :=
              "The audit model also limits punishment to one period. It adds private monitoring to a comparison that here takes the sanction payoff as given."
            kind := .formalPremise }
        , { sourceId := "SRC.NT.SYN.MATT.18.21-35"
            readingIds :=
              ["R.SYN.MATT.18.21-35.PERSONAL",
               "R.SYN.MATT.18.21-35.PROTECTION"]
            role :=
              "The readings distinguish release of personal debt from conditions for renewed access. The game makes resumption of trust after one round part of the payoff path."
            kind := .thematicParallel }
        , { sourceId := "SRC.HIS.ORIGEN.DEPRINC"
            readingIds := ["R.HIS.ORIGEN.PEDAGOGICAL_APOKATASTASIS"]
            role :=
              "Origen gives discipline a restorative purpose. The repeated-game calculation asks when a sanction followed by restoration changes the incentive to deviate."
            kind := .thematicParallel } ]
      formalStatement :=
        "In a dilemma with payoffs T > R > P > S and discount factor 0 < δ < 1, write V = R/(1 − δ) for continued trust. A deviation pays T now and P one round later, then resumes the trust continuation at round two. Its discounted value T + δP + δ²V is at most V exactly when (T − R)/(R − P) ≤ δ."
      boundaryNote :=
        "The comparison restores the full trust continuation after a single sanction. Both the one-period gain T − R and the one-period loss R − P enter the threshold."
      flipsUnderReadings := [] }
  ]

theorem deepFoundationsAndGroundingsConclusions_ids_nodup :
    DDF.Sources.listNoDups (deepFoundationsAndGroundingsConclusions.map ConclusionEntry.id) = true := by decide

theorem deepFoundationsAndGroundingsConclusions_exact_counts :
    deepFoundationsAndGroundingsConclusions.length = 46 ∧
    deepFoundationsAndGroundingsConclusions.countP (fun e => e.domain == .ontologyAndGround) = 6 ∧
    deepFoundationsAndGroundingsConclusions.countP (fun e => e.domain == .physicsAndCosmology) = 14 ∧
    deepFoundationsAndGroundingsConclusions.countP (fun e => e.domain == .mathematicsAndInformation) = 18 ∧
    deepFoundationsAndGroundingsConclusions.countP (fun e => e.domain == .personhoodAndRedress) = 4 ∧
    deepFoundationsAndGroundingsConclusions.countP (fun e => e.domain == .institutionsAndSafeguarding) = 4 := by decide

end DDF.Kernel
