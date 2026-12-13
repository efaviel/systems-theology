import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

/-!
# Primary-Source to Formal-Premise Reading Projection Bridge

Explicit, auditable translation layer mapping registered primary-source
readings (original-language Scripture, historical/patristic witnesses, empirical
studies, and extended modeling premises in `DDF.Sources`) to the executable
`LogicEngine` formal premise readings (`R.PREM.*`) they entail, support, or
constrain.

## Why Primary Texts Never Silently Jump to Mathematics

A core anti-smuggling rule of the DDF kernel is that no ancient passage,
historical report, or empirical study can silently alter an equation or profile
verdict. Every inferential step from a primary reading (`sourceReadingId`) to a
formal parameter premise (`targetPremiseReadingId`) must appear as a typed
`PrimaryReadingProjection` row in `primaryToPremiseBridge` (`402` kernel-checked
rows across `32` distinct formal premise targets), accompanied by its
`BridgeStrength` and plain-language `rationale`. Every `(sourceReadingId,
targetPremiseReadingId)` pair is verified against `DDF.Sources.allReadings` by
`DDF.Kernel.primaryToPremiseBridge_valid` in `RegistryVerification.lean`.

## Three `BridgeStrength` Modes

- `.entails`: hard deductive entailment binding directly into profile parameters.
- `.supports`: on the `60` weighted Hinge 3 prerogative-evidence entries
  (`projW` carrying `empiricalClassLR`), feeds copy-discounted Bayesian
  likelihood aggregation grouped by `witnessStream`; on non-Hinge-3 entries and
  the `11` unit-LR Hinge 3 MDL coding-cost entries, binds the target premise
  directly into profile parameters.
- `.constrains`: bounding or methodological caution reading that binds its
  target premise directly (and on `TestimonyDependence`, allows a copy-dependence
  constraint to coexist with `.supports` independent-stream witnesses while
  keeping copy-dependence discounting active).

## Major Formal Axes Covered Across the 32 Buckets

1. **Hinge 1 (Personal Fidelity vs. Axiarchic Selector):** `R.PREM.H1.PERSONAL_OWNER`,
   `LOCAL_RESTORER`, `NO_RESTORER`.
2. **Hinge 2 (Evidential Horror & Hiddenness):** `R.PREM.H2.SENSITIVE_NOSEEUM`,
   `SKEPTICAL_NEUTRAL_MISS`, `RESOLUTION_OFFSETS_COST`, `ADVERSE_RESOLVED_COST`.
3. **Hinge 3 (Creator vs. Commissioned Agent & Symmetric Cultic-Exception Clauses):**
   `60` weighted evidence rows (`PREROGATIVE_CLEARS_PENALTY` vs.
   `COMMISSIONED_AGENT_SUFFICES`) tagged by transmission stream (`"ot"`,
   `"johannine"`, `"synoptic"`, `"pauline"`, `"hebrews_catholic"`,
   `"revelation"`, `"second_temple"`, `"patristic"`, `"independent"`), plus `11`
   unit-LR MDL coding-cost rows enforcing strict symmetry: `5`
   `INCARNATION_PENALTY_BITS` rows (Creator model absorbs kenosis, economic
   subordination, and Platonic/Hellenistic incarnation cost at a 3-bit penalty)
   balanced by `6` `CREATOR_SHORTER_BITS` symmetric cultic-exception clauses
   (Rev 5, Pliny, Alexamenos, Kefar Othnay, Melito, Polycarp: Commissioned-Agent
   model absorbs early corporate worship of Jesus as God at a symmetric 3-bit
   agent specification cost).
4. **Hinge 4 (Free Refusal vs. Restorative Grace & Finality):**
   `UNIFORM_CAP`, `CONDITIONAL_SEAL`, `HARDENING`, `OSCILLATION`, `VOLUNTARY_ONLY`.
5. **Hinge 5 (Pre-Human Animal Pain & Lawful Reserve):**
   `POSITIVE_RESERVE` (`w > 0`) vs. `ZERO_RESERVE` (`w = 0`).
6. **Safeguarding:** `R.PREM.SAFE.STRENGTHENED` vs. `STATIC_TWELVE`.
7. **Allocation & Non-Fungible Redress:** `R.PREM.ALLOC.BEARER_FLOOR` vs. `AGGREGATE_SUM`.
8. **Ontology Grounding & Modal Creation:** `WELLFOUNDED_GROUND` vs.
   `BRUTE_OR_REGRESS`; `CREATIVE_FREEDOM_L0` vs. `GLOBAL_COLLAPSE_L4`.
9. **Personal Identity Continuity:** `NUMERICAL_CONTINUITY` vs. `QUALITATIVE_REPLICA`.
10. **Testimony & Copy-Dependence:** `INDEPENDENT_WITNESSES` vs. `LATENT_COPY_MIX`.
11. **Mind & AI Moral Standing:** `OPEN_STANDING` vs. `BEHAVIORAL_SUFFICIENCY`.
-/

namespace DDF.Kernel.ReadingBridge

open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

/-! ## Bridge Types and Row Constructors -/

/-- Strength of the inferential link from a primary-source reading to a
formal premise reading in `LogicEngine`:
- `entails`: hard deductive entailment binding directly into profile parameters.
- `supports`: triggers weighted copy-discounted Bayesian aggregation on the
  60 Hinge 3 prerogative-evidence entries (`isWeightedHinge3Projection`), while
  non-Hinge-3 `.supports` entries (and the 11 unit-LR Hinge 3 coding-bit
  entries) bind their target premise directly into profile parameters.
- `constrains`: tags bounding or methodological caution readings for audit
  clarity and binds their target premise directly into profile parameters (on
  `TestimonyDependence`, a `.constrains` copy-dependence bound also permits
  coexistence with `.supports` independent-stream witnesses while keeping
  copy-dependence discounting active). -/
inductive BridgeStrength where
  /-- Hard deductive entailment from the primary reading to the target formal premise. -/
  | entails
  /-- Evidential support (weighted copy-discounted LR on Hinge 3 evidence rows; direct premise binding elsewhere). -/
  | supports
  /-- Bounding or methodological constraint (also permits copy-dependence coexistence on testimony). -/
  | constrains
  deriving DecidableEq, Repr, Inhabited

/-- Machine-readable lowercase code for a `BridgeStrength` value. -/
def BridgeStrength.code : BridgeStrength → String
  | .entails => "entails"
  | .supports => "supports"
  | .constrains => "constrains"

/-- Kernel-checked projection entry from a primary-source reading ID to an
executable `LogicEngine` premise reading ID.
- `likelihoodFactor` holds the calibrated empirical class likelihood ratio for
  weighted Hinge 3 evidence rows and `1` (neutral likelihood) for direct-binding
  and MDL coding-cost rows.
- `witnessStream` tags the literary or historical transmission stream
  (`"johannine"`, `"synoptic"`, `"pauline"`, `"hebrews_catholic"`,
  `"revelation"`, `"ot"`, `"second_temple"`, `"patristic"`, or `"independent"`
  for external/hostile non-Christian witnesses) so `LogicEngine` applies
  per-stream copy-dependence discounting instead of double-counting shared
  traditions. -/
structure PrimaryReadingProjection where
  /-- Registered primary-source `ReadingOption.readingId` (never `R.PREM.*`). -/
  sourceReadingId : String
  /-- Registered executable formal premise ID (`R.PREM.*`) activated by this projection. -/
  targetPremiseReadingId : String
  /-- Inferential strength (`entails`, `supports`, or `constrains`). -/
  strength : BridgeStrength
  /-- Concise plain-language justification connecting `sourceReadingId` to `targetPremiseReadingId`. -/
  rationale : String
  /-- Empirical class likelihood ratio for weighted Hinge 3 evidence (`1` for unweighted/MDL rows). -/
  likelihoodFactor : Rat := 1
  /-- Literary or historical transmission stream used for per-stream copy-dependence discounting. -/
  witnessStream : String := "independent"
  deriving DecidableEq, Repr, Inhabited

/-- Smart constructor for standard unweighted projections (`likelihoodFactor := 1`,
`witnessStream := "independent"`). -/
private def proj (src dst : String) (st : BridgeStrength) (rat : String) :
    PrimaryReadingProjection :=
  { sourceReadingId := src
    targetPremiseReadingId := dst
    strength := st
    rationale := rat }

/-- Smart constructor for weighted Hinge 3 projections attaching an explicit
likelihood factor (`empiricalClassLR` or `1` for MDL coding-cost rows) and
literary/historical `witnessStream`. -/
private def projW (src dst : String) (st : BridgeStrength) (lr : Rat)
    (stream : String) (rat : String) : PrimaryReadingProjection :=
  { sourceReadingId := src
    targetPremiseReadingId := dst
    strength := st
    rationale := rat
    likelihoodFactor := lr
    witnessStream := stream }

/-! ## Canonical Old Testament Projection Buckets (`R.OT.*`, `R.OTTH.*`, `R.OTWP.*`) -/

/-- Bucket 0 (`R.OT.*`): core Old Testament projections spanning Hinge 1
(Exod 3:14 personal fidelity), Hinge 2 (Job 38-42 epistemic limit, Pss 22 & 88
lament), Hinge 3 (Dan 7 & Prov 8 Creator vs. Agent pairs in the `"ot"` stream),
Hinge 5 (Job 38-42 non-selective order), Safeguarding (Deut 19 emergency veto),
Allocation (Gen 1, Deut 24, Ezek 18 bearer floors), Ontology (Gen 1, Ps 33, Jer 10),
Personal Identity (Gen 2, Isa 26), and Testimony corroboration (Deut 19). -/
private def bucketOT : List PrimaryReadingProjection :=
  [ proj "R.OT.EXOD.3.14.PRESENCE" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Covenantal presence assigns the promissory pledge directly to the speaking divine source."
  , proj "R.OT.EXOD.3.14.ASEITY" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Self-existent divine identity grounds personal ultimate ownership."
  , proj "R.OT.JOB.38.1-42.6.EPISTEMIC_LIMIT" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .constrains
      "Creaturely epistemic limits constrain expected detection sensitivity for ultimate reasons."
  , proj "R.OT.PS.22.1-2.UNANSWERED_ADDRESS" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Unanswered cry registers the evidential pressure of missing diagnostic sightings."
  , proj "R.OT.PS.88.1-18.UNRESOLVED_LAMENT" "R.PREM.H2.ADVERSE_RESOLVED_COST" .supports
      "Lament closing without mortal resolution keeps the observed cost unoffset on mortal evidence."
  , projW "R.OT.DAN.7.13-14.HEAVENLY_PREROGATIVE" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .exaltedThroneOrJudge) "ot"
      "Universal pelach service and cloud-riding imagery support divine prerogative."
  , projW "R.OT.DAN.7.13-14.COMMISSIONED_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "ot"
      "Conferred dominion from the Ancient of Days models a commissioned heavenly agent."
  , projW "R.OT.PROV.8.22-31.ETERNAL_LOGOS" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .instrumentalCreationAgency) "ot"
      "Reading Proverbs 8 Wisdom as eternal uncreated Word supports Creator identity."
  , projW "R.OT.PROV.8.22-31.CREATED_WISDOM" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "ot"
      "Reading qanah as 'created' models Wisdom as a first-created cosmic deputy."
  , proj "R.OT.JOB.38.1-42.6.NONSELECTIVE_DESIGN" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Job 38-42 wild creation frames non-selective regular order compatible with positive reserve w."
  , proj "R.OT.DEUT.19.15-21.EMERGENCY_VETO" "R.PREM.SAFE.STRENGTHENED" .supports
      "Separating criminal conviction from emergency victim protection supports strengthened safeguarding; in the Stage 2 calibrated cohort example (prior, sensitivity, and false-alarm inputs), a single report yields posterior 4/23, exceeding the interim protection cutoff while remaining below preponderance."
  , proj "R.OT.GEN.1.26-28.SHARED_IMAGE" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Universal image-bearing dignity enforces per-bearer moral floors over utilitarian sacrifice."
  , proj "R.OT.DEUT.24.16.PERSONAL_LIABILITY" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Non-transferable individual liability forbids trading one bearer's harm for aggregate gains."
  , proj "R.OT.EZEK.18.4-20.ACTOR_ACCOUNTABILITY" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Individualized moral accounting anchors bearer-indexed redress."
  , proj "R.OT.GEN.1.1-3.EX_NIHILO" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Creation from nothing locates the root of all contingent beings in an ungrounded Creator."
  , proj "R.OT.GEN.1.1-3.ORDERING" "R.PREM.ONT.BRUTE_OR_REGRESS" .supports
      "Ordering a pre-existing deep leaves ultimate origination ungrounded in the opening clause."
  , proj "R.OT.PS.33.6-9.EFFECTIVE_WORD" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Effective divine speech grounding cosmic existence supports a well-founded ultimate root."
  , proj "R.OT.JER.10.10-12.LIVING_MAKER" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "The living Maker of earth contrasts contingent idols with an ungrounded source."
  , proj "R.OT.GEN.2.7.LIVING_BEING" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Animated embodied personhood grounds individual bearer identity rather than copyable abstraction."
  , proj "R.OT.ISA.26.19.BODILY_RISING" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Bodily rising of dead dwellers restores the original bearers themselves."
  , proj "R.OT.DEUT.19.15-21.CORROBORATION" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Statutory multi-witness corroboration targets genuinely independent testimony."
  ]

/-- Bucket 1 (`R.OTTH.*`): Torah and OT History projections (Lev 25 Jubilee
household restoration -> non-fungible per-bearer allocation floor). -/
private def bucketOTTH : List PrimaryReadingProjection :=
  [ proj "R.OTTH.LEV.25.8-55.RESTORATION" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Jubilee household restoration anchors non-fungible per-bearer floors."
  ]

/-- Bucket 2 (`R.OTWP.*`): OT Wisdom and Prophets projections covering Hinge 3
(Ps 110 & Isa 9 Creator vs. Agent pairs in `"ot"`), Hinge 4 (Isa 66 conditional
cessation), Hinge 5 (Jonah 4 animal regard), and Personal Identity continuity
(Job 19, Ps 16, Ps 139). -/
private def bucketOTWP : List PrimaryReadingProjection :=
  [ projW "R.OTWP.PS110.DIVINE_CO_ENTHRONEMENT" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .exaltedThroneOrJudge) "ot"
      "Co-enthronement at YHWH's right hand supports shared divine sovereignty."
  , projW "R.OTWP.PS110.DELEGATED_DAVIDIC_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "ot"
      "Delegated Davidic vicegerent reading fits commissioned agency."
  , projW "R.OTWP.ISA9.DIVINE_TITLE_CHRISTOLOGY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "ot"
      "El Gibbor title taken literally supports Creator identification."
  , projW "R.OTWP.ISA9.ROYAL_THRONE_EPITHET" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "ot"
      "Royal accession epithet reading fits a commissioned Davidic king."
  , proj "R.OTWP.ISA66.CORPSE_CESSATION_FINALITY" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Isaiah 66 corpse imagery models terminal death rather than endless live torment."
  , proj "R.OTWP.JON4.NONHUMAN_MORAL_CONSIDERABILITY" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Divine care for animals alongside lawful order aligns with non-selective reserve."
  , proj "R.OTWP.JOB19.BODILY_VINDICATION" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Embodied post-mortem vindication requires the same Job to see his Vindicator."
  , proj "R.OTWP.PS16.RESURRECTION_HOPE_BEYOND_CORRUPTION" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Enduring communion beyond decay preserves numerical personal continuity."
  , proj "R.OTWP.PS139.EXHAUSTIVE_KNOWLEDGE_EMBODIED_WORTH" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Exhaustive divine knowledge anchors numerical bearer identity across bodily change."
  ]

/-! ## Gospels and Acts Projection Buckets (`R.GA.*`, `R.SYN.*`, `R.JA.*`) -/

/-- Bucket 3 (`R.GA.*` with next letter `< 'M'`): John, Acts, and Luke
projections spanning Hinge 3 (John 1, 5, 8:58, 10:30, 20:28 Creator vs. Agent
pairs in `"johannine"`), Hinge 4 (John 12:32 & Acts 3:21 restorative grace),
Safeguarding (Luke 17:3-4 forgiveness vs. unsafe access), and Testimony
(Luke 1 preface eyewitness inquiry vs. literary convention). -/
private def bucketGABeforeM : List PrimaryReadingProjection :=
  [ projW "R.GA.JOHN1.CREATOR_LOGOS" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .soleCosmicCreator) "johannine"
      "Unrestricted creation-mediation of the Word supports divine-identity prerogative odds."
  , projW "R.GA.JOHN1.COMMISSIONED_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "johannine"
      "Reading Logos as a commissioned envoy keeps evidence within the agent hypothesis."
  , projW "R.GA.JOHN1.IMPERSONAL_WISDOM" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "johannine"
      "Reading primordial Logos as impersonal divine expression favors the commissioned-agent reading."
  , projW "R.GA.JOHN5.DIVINE_PREROGATIVE" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "johannine"
      "Shared life-giving and judicial honor supports the self-revelation Creator reading."
  , projW "R.GA.JOHN5.DELEGATED_AGENCY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "johannine"
      "Reading John 5 authority as delegated agency supports the commissioned-agent reading."
  , projW "R.GA.JOHN8.58.DIVINE_SELF_IDENTIFICATION" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "johannine"
      "Absolute ego eimi self-identification supports Creator identity."
  , projW "R.GA.JOHN8.58.PREEXISTENT_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "johannine"
      "Preexistent envoy reading accommodates priority over Abraham without Creator identity."
  , projW "R.GA.JOHN10.30.SHARED_DIVINE_IDENTITY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "johannine"
      "Shared keeping power and unity reading supports Creator identity."
  , projW "R.GA.JOHN10.30.UNITY_OF_ACTION" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "johannine"
      "Functional unity of mission reading remains compatible with a commissioned agent."
  , projW "R.GA.JOHN20.28.DIVINE_ADDRESS" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "johannine"
      "Direct vocative confession 'my Lord and my God' supports Creator identity."
  , projW "R.GA.JOHN20.28.REPRESENTATIVE_TITLE" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "johannine"
      "Representative-title reading keeps Thomas's confession within commissioned agency."
  , proj "R.GA.JOHN12.32.UNIVERSAL_RESTORATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Universal drawing reading aligns with effective eventual reconciliation without final loss."
  , proj "R.GA.ACTS3.21.UNIVERSAL_RESTORATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Universal apokatastasis reading aligns with eventual restorative convergence."
  , proj "R.GA.LUKE17.3-4.FORGIVENESS_DISTINCT_FROM_UNSAFE_ACCESS" "R.PREM.SAFE.STRENGTHENED" .supports
      "Separating personal release from trust restoration enforces strengthened safeguarding."
  , proj "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING" "R.PREM.SAFE.STATIC_TWELVE" .supports
      "Conflating forgiveness with immediate access bypasses strengthened restoration gates (blocked by philology gate)."
  , proj "R.GA.LUKE1.LITERARY_CREDENTIALS" "R.PREM.EPIST.LATENT_COPY_MIX" .supports
      "Conventional literary preface reading leaves source copy-dependence open."
  , proj "R.GA.LUKE1.EYEWITNESS_INQUIRY" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Tracing transmitted eyewitness inquiries supports distinct primary witness chains."
  ]

/-- Bucket 4 (`R.GA.*` with next letter `>= 'M'`): Mark and Matthew projections
covering Hinge 3 (Mark 2, Mark 14:62, Matt 28:18-19 Creator vs. Agent pairs in
`"synoptic"`), Hinge 4 (Matt 25:46, Mark 9, Matt 10:28, Matt 12:32 spanning
universal restoration, conditional cessation, and irrevocable hardening), and
Safeguarding (Matt 18:15 private-dispute scope vs. abuse-mediation misreading). -/
private def bucketGAFromM : List PrimaryReadingProjection :=
  [ projW "R.GA.MARK2.DIVINE_PREROGATIVE" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "synoptic"
      "Exercising reserved authority to forgive sins supports Creator identity."
  , projW "R.GA.MARK2.DELEGATED_AGENCY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "synoptic"
      "Delegated authority reading accommodates forgiveness on earth under an agent model."
  , projW "R.GA.MARK14.62.DIVINE_ENTHRONEMENT" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .exaltedThroneOrJudge) "synoptic"
      "Co-enthronement with divine Power supports Creator prerogative."
  , projW "R.GA.MARK14.62.VINDICATED_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "synoptic"
      "Vindicated messianic agent reading fits Daniel 7 court investiture."
  , projW "R.GA.MATT28.19.SHARED_DIVINE_NAME" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "synoptic"
      "Singular triadic baptismal name supports shared divine identity."
  , projW "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .subordinationOrLimitation) "synoptic"
      "Conferred authority ('was given to me') supports commissioned agency."
  , proj "R.GA.MATT25.46.RESTORATIVE_PRUNING" "R.PREM.H4.UNIFORM_CAP" .supports
      "Corrective kolasis reading supports finite restorative discipline."
  , proj "R.GA.MARK9.PURIFYING_SALT_FIRE" "R.PREM.H4.UNIFORM_CAP" .supports
      "Purifying fire-salt reading aligns with restorative refinement."
  , proj "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Destruction of both soul and body supports voluntary conditional cessation after refusal."
  , proj "R.GA.MATT25.46.CONDITIONAL_CESSATION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Permanent exclusion/cessation reading of Matthew 25:46 models voluntary conditional finality."
  , proj "R.GA.MARK9.CONSUMING_FIRE_CESSATION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Consuming-fire cessation reading aligns with voluntary conditional finality."
  , proj "R.GA.MATT12.32.IRREVOCABLE_REFUSAL" "R.PREM.H4.HARDENING" .supports
      "Irrevocable refusal against clear light models cumulative hardening closing future assent."
  , proj "R.GA.MATT25.46.ECT" "R.PREM.H4.HARDENING" .supports
      "Unending conscious exclusion without cessation models irrevocable hardening closing assent."
  , proj "R.GA.MATT18.15.PRIVATE_DISPUTE_SCOPE_NOT_ABUSE_MEDIATION" "R.PREM.SAFE.STRENGTHENED" .supports
      "Scoping Matthew 18:15 away from compulsory abuse mediation enforces strengthened safeguarding."
  , proj "R.GA.MATT18.15.UNIVERSAL_CONFRONTATION_MISREADING" "R.PREM.SAFE.STATIC_TWELVE" .supports
      "Universal private-confrontation prerequisite degrades independent external reporting."
  ]

/-- Bucket 5 (`R.SYN.*`): Synoptic extended Hinge 3 limitation sayings (Mark
13:32, Matt 24:36). Notice the symmetric MDL pairing: the kenotic readings carry
unit likelihood (`1`) and charge `R.PREM.H3.INCARNATION_PENALTY_BITS` (3-bit
incarnation cost), while the rival agent readings carry the empirical
subordination/limitation likelihood ratio favoring `COMMISSIONED_AGENT_SUFFICES`. -/
private def bucketSYN : List PrimaryReadingProjection :=
  [ projW "R.SYN.MARK.13.32.KENOSIS" "R.PREM.H3.INCARNATION_PENALTY_BITS" .supports 1 "synoptic"
      "Kenotic human-knowledge limitation keeps the saying neutral in likelihood while incurring the 3-bit incarnation specification cost."
  , projW "R.SYN.MARK.13.32.AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .subordinationOrLimitation) "synoptic"
      "Reserved-hour ignorance reading favors a subordinate commissioned agent."
  , projW "R.SYN.MATT.24.36.KENOSIS" "R.PREM.H3.INCARNATION_PENALTY_BITS" .supports 1 "synoptic"
      "Kenotic reading accommodates genuine human epistemic limitation at the 3-bit incarnation specification cost."
  , projW "R.SYN.MATT.24.36.AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .subordinationOrLimitation) "synoptic"
      "Commissioned-agent reading treats non-omniscience as direct evidence against Creator identity."
  ]

/-- Bucket 6 (`R.JA.*`): John/Acts extended projections pairing John 14 economic
subordination (unit-LR `INCARNATION_PENALTY_BITS`) vs. ontological subordination
(`COMMISSIONED_AGENT_SUFFICES`), plus Acts 9 hostile-witness conversion
(`INDEPENDENT_WITNESSES`). -/
private def bucketJA : List PrimaryReadingProjection :=
  [ projW "R.JA.JOHN14.ECONOMIC_SUBORDINATION" "R.PREM.H3.INCARNATION_PENALTY_BITS" .supports 1 "johannine"
      "Economic taxis reading reconciles Father-Son mission asymmetry at the 3-bit incarnation specification cost."
  , projW "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .subordinationOrLimitation) "johannine"
      "Ontological subordination reading favors a commissioned agent distinct from the Creator."
  , proj "R.JA.ACTS9.HOSTILE_WITNESS_CONVERSION" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Hostile-witness conversion provides an asymmetric witness independent of prior followers."
  ]

/-! ## Epistles, Revelation, and Canonical Completion Buckets (`R.ER.*`, `R.PAUL.*`, `R.CR.*`, `R.CC.*`) -/

/-- Bucket 7 (`R.ER.*` with next letter `< 'H'`): Epistles/Rev core (Col 1,
1 Cor 5/8/15, Eph 1, 1 Tim 2/4/5, 2 Thess 1) covering Hinge 3 (`"pauline"`
stream), Hinge 4 (universal restoration vs. conditional extinction), Safeguarding
(anti-coverup & elder accountability), Personal Identity (somatic continuity vs.
replica risk), and Testimony (early pre-Pauline creed in 1 Cor 15). -/
private def bucketERBeforeH : List PrimaryReadingProjection :=
  [ projW "R.ER.COL1.CREATOR_SUPREMACY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .soleCosmicCreator) "pauline"
      "Unrestricted creation in, through, and for the Son supports Creator identity."
  , projW "R.ER.COL1.WISDOM_FIRST_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "pauline"
      "Reading firstborn of creation as first-created cosmic deputy favors commissioned agency."
  , projW "R.ER.1COR8.SHEMA_INCLUSION" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .soleCosmicCreator) "pauline"
      "Including Jesus inside the Shema's creative confession supports Creator identity."
  , projW "R.ER.1COR8.SUBORDINATE_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "pauline"
      "Instrumental preposition di' hou read as subordinate agent supports commissioned agency."
  , proj "R.ER.1COR15.UNIVERSAL_VIVIFICATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Symmetric Adam-Christ vivification aligns with uniform restorative convergence."
  , proj "R.ER.EPH1.RECAPITULATION_UNIVERSAL" "R.PREM.H4.UNIFORM_CAP" .supports
      "Universal summing-up of all things in Christ supports restorative convergence."
  , proj "R.ER.1TIM2.UNIVERSAL_SALVIFIC_WILL" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Stage 2 pairing: universal salvific desire (thelei) and ransom provision for all are modeled alongside non-coercive creaturely freedom to accept or refuse."
  , proj "R.ER.1TIM2.EFFICACIOUS_UNIVERSALISM" "R.PREM.H4.UNIFORM_CAP" .supports
      "Efficacious universal salvific will supports uniform convergence."
  , proj "R.ER.1TIM4.STAGED_UNIVERSAL" "R.PREM.H4.UNIFORM_CAP" .supports
      "Staged universal salvation reading aligns with eventual universal reconciliation."
  , proj "R.ER.2THESS1.CONDITIONAL_EXTINCTION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Eternal destruction reading models irreversible conditional cessation."
  , proj "R.ER.1TIM5.CORROBORATED_PUBLIC_ACCOUNTABILITY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Impartial admission of elder charges without prejudgment supports strengthened safeguarding."
  , proj "R.ER.1COR5.ANTI_COVERUP_EXCLUSION" "R.PREM.SAFE.STRENGTHENED" .supports
      "Anti-coverup communal boundary enforcement aligns with strengthened safeguarding."
  , proj "R.ER.1COR15.TRANSFORMED_SOMATIC_CONTINUITY" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Transformed somatic resurrection preserves numerical continuity of the same bearer."
  , proj "R.ER.1COR15.PNEUMATIC_SUBSTANCE_MODEL" "R.PREM.ONT.QUALITATIVE_REPLICA" .supports
      "Treating the resurrection body as an unrelated celestial replacement risks replica failure."
  , proj "R.ER.1COR15.EARLY_EYEWITNESS_TRADITION" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Early pre-Pauline formula names multiple distinct appearance chains."
  ]

/-- Bucket 8 (`R.ER.*` with next letter `>= 'H'`): Phil 2, Heb 1/10, Rom 5/8/9/11,
Titus 2, Jude 7, and Rev 1/5/20/21 covering Hinge 3 (including the symmetric
`R.ER.REV5.AGENT_CULTIC_EXCEPTION` 3-bit agent specification clause opposite
`JOINT_COSMIC_WORSHIP`), Hinge 4 (universal mercy, second-death cessation, and
apostasy hardening), and Hinge 5 (Rom 8 pre-human teleological reserve). -/
private def bucketERFromH : List PrimaryReadingProjection :=
  [ projW "R.ER.PHIL2.PREEXISTENT_IDENTITY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "pauline"
      "Preexistent equality and Isaiah 45:23 acclamation support Creator identity."
  , projW "R.ER.PHIL2.ADAM_EXALTATION" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "pauline"
      "Adamic obedience and bestowed-name exaltation support commissioned agency."
  , projW "R.ER.HEB1.ONTOLOGICAL_RADIANCE" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .soleCosmicCreator) "hebrews_catholic"
      "Exact imprint of divine being and Psalm 102 creator address support Creator identity."
  , projW "R.ER.HEB1.APPOINTED_EXALTED_HEIR" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "hebrews_catholic"
      "Appointed royal heir reading emphasizes conferred messianic investiture."
  , projW "R.ER.ROM9.CHRIST_AS_GOD" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "pauline"
      "Punctuating Romans 9:5 as predicating God over all of Christ supports Creator identity."
  , projW "R.ER.ROM9.FATHER_DOXOLOGY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "pauline"
      "Punctuating Romans 9:5 as an independent blessing to the Father removes a direct divine predicate."
  , projW "R.ER.TITUS2.SHARP_SINGLE_REFERENT" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "pauline"
      "Single-referent Sharp construction 'our great God and Savior Jesus Christ' supports Creator identity."
  , projW "R.ER.TITUS2.DUAL_REFERENT_GLORY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "pauline"
      "Dual-referent construction distinguishes God from the appearing Savior."
  , projW "R.ER.TITUS2.CHRIST_AS_GLORY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "pauline"
      "Glory-apposition parse preserves the single shared article on the Father as great God and Savior while attaching Jesus Christ in remote apposition to the appearing Glory."
  , projW "R.ER.REV1.SHARED_FIRST_AND_LAST" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .yhwhExclusiveTextTransfer) "revelation"
      "Shared First-and-Last title supports Creator identity."
  , projW "R.ER.REV5.JOINT_COSMIC_WORSHIP" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "revelation"
      "Universal joint doxology to God and the Lamb alongside angelic refusal supports Creator identity."
  , projW "R.ER.REV5.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "revelation"
      "Commissioned-agent cultic-exception clause absorbs Revelation 5 joint worship at the 3-bit agent specification cost."
  -- Romans 5 scope and reception leave the dynamics open. The scalar margin
  -- is a distinct modeling premise in bucket PREMX.
  , proj "R.ER.ROM11.UNIVERSAL_MERCY_TRAJECTORY" "R.PREM.H4.UNIFORM_CAP" .supports
      "Mercy upon all trajectory aligns with restorative convergence."
  , proj "R.ER.REV21.POST_JUDGMENT_RESTORATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Post-judgment entry of kings and nations supports restorative convergence."
  , proj "R.ER.REV20.SECOND_DEATH_EXTINCTION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Second death as terminal cessation aligns with voluntary conditional finality."
  , proj "R.ER.JUDE7.IRREVERSIBLE_EXTINCTION_TYPE" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Sodom ash paradigm models irreversible results of terminal conditional judgment."
  , proj "R.ER.HEB10.IRREVERSIBLE_APOSTASY" "R.PREM.H4.HARDENING" .supports
      "Willful apostasy warning models irrevocable refusal and closed future assent."
  , proj "R.ER.ROM8.PREHUMAN_TELEOLOGICAL" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Pre-human creation subjected in hope aligns with a non-selective reserve."
  ]

/-- Bucket 9 (`R.PAUL.*`): Pauline extended projection (Rom 6:23 conditional
cessation wage of death -> `R.PREM.H4.CONDITIONAL_SEAL`). -/
private def bucketPAUL : List PrimaryReadingProjection :=
  [ proj "R.PAUL.ROM.6.23.CESSATION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Death as terminal wage contrasted with gifted eternal life supports conditional cessation."
  ]

/-- Bucket 10 (`R.CR.*`): Catholic Epistles and Revelation extended projections
covering Hinge 1 (Rev 4, 1 John 4), Hinge 2 (Rev 7, Heb 2), Hinge 4 (Rev 22,
1 John 5, Heb 6, Rev 3 voluntary non-coercive invitation), Hinge 5 (Heb 9 vs.
1 Pet 3-4 post-mortem encounter horizon), and Safeguarding (3 John Diotrephes
gatekeeping diagnosis). -/
private def bucketCR : List PrimaryReadingProjection :=
  [ proj "R.CR.REV4.VOLITIONAL_CREATION_CONTINGENCY" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Creation by sovereign will assigns ultimate origin to a personal agent."
  , proj "R.CR.1JOHN4.LOVE_ONTOLOGY_NON_COERCIVE" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Personal non-coercive love locates ultimate fidelity in a personal source."
  , proj "R.CR.REV7.MULTIETHNIC_CONSOLATION_AND_REDRESS" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Eschatological individual redress forecasts a post-mortem resolution factor offsetting mortal cost; in Hinge 2 formal accounting, promised future consolation stands alongside unminimized historical affliction without retroactively erasing the evidential weight of present horror."
  , proj "R.CR.HEB2.INCARNATIONAL_SOLIDARITY_HORRORS" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Incarnational solidarity frames mortal cost within an anticipated restorative resolution."
  , proj "R.CR.REV22.OPEN_GATE_POSTJUDGMENT_INVITATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Open-gate post-judgment invitation supports continuing restorative access."
  , proj "R.CR.1JOHN5.CONDITIONAL_LIFE_IN_THE_SON" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Immortality conditional on union with the Son aligns with voluntary conditional finality."
  , proj "R.CR.HEB6.IRREVERSIBLE_HARDENING_SEAL" "R.PREM.H4.HARDENING" .supports
      "Hebrews 6 impossibility of renewed repentance models cumulative hardening."
  , proj "R.CR.REV3.NON_COERCIVE_TABLE_INVITATION" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Knocking and invitation imagery constrains finality to non-coercive voluntary consent."
  , proj "R.CR.HEB9.POSTMORTEM_FINALITY_CUTOFF" "R.PREM.H5.ZERO_RESERVE" .supports
      "Strict mortal cutoff without post-mortem encounter sharpens mortal hiddenness pressure."
  , proj "R.CR.1PET3.POSTMORTEM_GOSPEL_ENCOUNTER" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Post-mortem proclamation reading relaxes strict mortal-only encounter predictions."
  , proj "R.CR.1PET4.6.POSTMORTEM_EVANGELIZATION" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Gospel proclaimed to the dead relaxes strict mortal-only hiddenness predictions."
  , proj "R.CR.3JOHN.INSTITUTIONAL_CAPTURE_DIAGNOSIS" "R.PREM.SAFE.STRENGTHENED" .supports
      "Diagnosing Diotrephes' gatekeeping motivates external veto-proof safeguarding."
  ]

/-- Bucket 11 (`R.CC.*`): Canonical completion anchors spanning Ontology
(1 Chr 29), Safeguarding (2 Kgs 22, 2 Chr 19, Rom 13, Obad 1), Allocation
(Deut 23, 1 Tim 1 anti-slavery floors), Hinge 3 (2 John incarnational boundary),
Hinge 2 (Ps 73, Eccl 9 honest lament vs. contingency), and Hinge 1 (Nah 1). -/
private def bucketCC : List PrimaryReadingProjection :=
  [ proj "R.CC.1CHR29.DERIVATIVE_STEWARDSHIP_ONTOLOGY" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Universal divine ownership grounds creaturely existence in a self-existent source."
  , proj "R.CC.2KGS22.INSTITUTIONAL_REDISCOVERY_AUDIT" "R.PREM.SAFE.STRENGTHENED" .supports
      "Rediscovering a written normative standard triggers independent public verification rather than suppression."
  , proj "R.CC.2CHR19.IMPARTIAL_JUDICIAL_INDEPENDENCE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Statutory judicial impartiality bans bribery and deference to institutional rank."
  , proj "R.CC.DEUT23.ANTI_EXTRADITION_SANCTUARY_LAW" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Banning return of escaped slaves protects an inviolable vulnerable-person floor."
  , proj "R.CC.1TIM1.CATEGORICAL_CONDEMNATION_OF_SLAVE_TRADING" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Categorically condemning kidnappers/slave-traders protects non-fungible bodily standing."
  , projW "R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "johannine"
      "Confessing Jesus Christ coming in flesh enforces incarnational boundary markers."
  , proj "R.CC.ROM13.FUNCTIONAL_SERVANT_SCOPE_LIMIT" "R.PREM.SAFE.STRENGTHENED" .supports
      "Functional accountability of civil rulers precludes unconditional deference to abusive power."
  , proj "R.CC.PS73.HONEST_EMPIRICAL_LAMENT_AND_HORIZON" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Acknowledging observable injustice while weighing long-horizon resolution tracks Hinge 2."
  , proj "R.CC.ECCL9.ANTI_PROSPERITY_EMPIRICAL_REALISM" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Rejecting mechanical earthly retribution keeps observed suffering evidentially salient."
  , proj "R.CC.ECCL9.RADICAL_SKEPTICAL_CONTINGENCY" "R.PREM.H2.ADVERSE_RESOLVED_COST" .supports
      "Radical chance reading leaves observed cost unresolved under earthly outcomes."
  , proj "R.CC.OBAD1.BYSTANDER_COMPLICITY_ETHIC" "R.PREM.SAFE.STRENGTHENED" .supports
      "Indicting passive bystanders during neighbor-predation reinforces mandatory active protection."
  , proj "R.CC.NAH1.PATIENCE_NONIMPUNITY_REFUGE" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Personal refuge paired with non-impunity anchors personal moral vindication."
  ]

/-! ## Eight Canonical Scripture Expansion Buckets (`R.SE1.*` through `R.SE8.*`)

These eight buckets (`12..19`) bridge the expanded canonical Scripture coverage
modules (Torah, OT History, Wisdom/Psalms, Major Prophets, Minor Prophets,
Synoptics, John/Acts, Epistles/Revelation) into Safeguarding, Allocation floors,
Hinges 1-5, Ontology/Creation, Personal Identity, and Testimony axes.
-/

/-- Bucket 12 (`R.SE1.*`): Torah expansion (civil disobedience, petition reform,
Hagar/El-Roi, distributed governance, anti-trafficking, unseen vulnerability,
impartial courts, and sign-testing bounds). -/
private def bucketSE1 : List PrimaryReadingProjection :=
  [ proj "R.SE1.EXOD.1.15-21.CIVIL_DISOBEDIENCE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Midwives disobeying infanticidal state orders establish a protective duty above institutional decrees."
  , proj "R.SE1.NUM.27.1-11.LEGAL_PRECEDENT_BY_PETITION" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Daughters of Zelophehad establish public statutory reform correcting structural exclusion."
  , proj "R.SE1.GEN.16.1-14.DIVINE_SOLIDARITY_EL_ROI" "R.PREM.H1.PERSONAL_OWNER" .supports
      "YHWH hearing abused Hagar as El-Roi anchors personal covenantal attention to vulnerable bearers."
  , proj "R.SE1.EXOD.18.13-27.DISTRIBUTED_GOVERNANCE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Vetted tiered judicial governance prevents single-point authority capture."
  , proj "R.SE1.EXOD.21.16.ANTI_TRAFFICKING_BAN" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Capital ban on kidnapping and selling human beings protects an inviolable bodily floor."
  , proj "R.SE1.LEV.19.9-14.UNSEEN_VULNERABILITY_ETHIC" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Gleaning, prompt pay, and protecting the deaf and blind enforce floors for unseen vulnerability."
  , proj "R.SE1.NUM.35.9-34.DUE_PROCESS_ANTI_BRIBERY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Asylum cities and the ban on blood-ransom enforce impartial due process without wealth immunity."
  , proj "R.SE1.DEUT.1.16-17.IMPARTIAL_JUDICIAL_CHARTER" "R.PREM.SAFE.STRENGTHENED" .supports
      "Hearing small, great, and resident alien without partiality or fear mandates independent adjudication."
  , proj "R.SE1.DEUT.13.1-11.EPISTEMIC_SIGN_TESTING" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Fulfilled wonders alone are constrained from overriding normative and testimonial verification bounds."
  ]

/-- Bucket 13 (`R.SE2.*`): OT History expansion (clerical abuse sentencing,
victim witness vs. cover-up, rigged state trials, captive mercy, judicial
separation, and unresolved historical lament). -/
private def bucketSE2 : List PrimaryReadingProjection :=
  [ proj "R.SE2.1SAM.2.12-17.22-25.CLERICAL_ABUSE_JUDICIAL_SENTENCE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Judicial sentence on Eli's predatory sons rejects clerical immunity for sanctuary abuse."
  , proj "R.SE2.2SAM.13.1-22.VICTIM_WITNESS_AND_ROYAL_NEGLECT" "R.PREM.SAFE.STRENGTHENED" .supports
      "Tamar's named testimony alongside royal inaction indicts internal family cover-up."
  , proj "R.SE2.1KGS.21.1-24.WEAPONIZED_LAW_AS_STATE_MURDER" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Naboth's ancestral-land protection and indictment of rigged trials protect non-fungible rights against state seizure."
  , proj "R.SE2.2KGS.6.15-23.CAPTIVE_MERCY_COUNTER_NORM" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Forbidding execution of captured raiders and feeding them affirms captive dignity floors."
  , proj "R.SE2.2CHR.19.5-11.IMPARTIAL_JUDICIARY_AND_SEPARATION" "R.PREM.SAFE.STRENGTHENED" .supports
      "Prohibiting partiality and bribes while separating religious and royal courts strengthens oversight."
  , proj "R.SE2.2CHR.15.1-7.IMMEDIATE_RETRIBUTION_LIMIT" "R.PREM.H2.SENSITIVE_NOSEEUM" .constrains
      "Bounding conditional reward formulas keeps unresolved present suffering evidentially salient."
  , proj "R.SE2.NEH.9.6-37.UNRESOLVED_IMPERIAL_SUBJUGATION" "R.PREM.H2.ADVERSE_RESOLVED_COST" .supports
      "Closing lament over continuing imperial servitude keeps unresolved historical cost visible."
  ]

/-- Bucket 14 (`R.SE3.*`): Wisdom & Psalms expansion (Job's honest protest and
civic advocacy, Ps 24 creation ownership, Ps 94 anti-capture critique, Ps 146
solidarity, Prov 12 animal welfare, Eccl 5 restraint, Song 2 uncoerced consent). -/
private def bucketSE3 : List PrimaryReadingProjection :=
  [ proj "R.SE3.JOB.42.TRUTHFUL_PROTEST_AND_DAUGHTERS_EQUALITY" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Divine vindication of Job's candid lament over mechanical retribution preserves evidential honesty."
  , proj "R.SE3.JOB.9.EMPIRICAL_INDICTMENT_INDISCRIMINATE_SUFFERING" "R.PREM.H2.ADVERSE_RESOLVED_COST" .supports
      "Observing indiscriminate disaster across blameless and wicked maintains observed mortal cost."
  , proj "R.SE3.JOB.29.ACTIVE_CIVIC_ADVOCACY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Investigating unknown cases and halting predators models proactive safeguarding duty."
  , proj "R.SE3.PS.24.CREATION_OWNERSHIP_RELATIVIZES_PROPERTY" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Grounding earth and its inhabitants in YHWH's creative ownership locates contingency in a Creator."
  , proj "R.SE3.PS.94.CRITIQUE_OF_LEGALIZED_OPPRESSION" "R.PREM.SAFE.STRENGTHENED" .supports
      "Rejecting thrones that codify wrongdoing by statute precludes hiding behind static compliance."
  , proj "R.SE3.PS.146.CREATOR_SOLIDARITY_WITH_MARGINALIZED" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Identifying the Maker of heaven and earth by active solidarity with the oppressed anchors personal fidelity."
  , proj "R.SE3.PROV.12.ANIMAL_WELFARE_RIGHTEOUSNESS" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Moral regard for domestic animal well-being aligns with non-indifferent lawful creation order."
  , proj "R.SE3.ECCL.5.EPISTEMIC_RESTRAINT_IN_WORSHIP" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .constrains
      "Creaturely epistemic restraint constrains overconfident inference from silent observations."
  , proj "R.SE3.SONG.2.CONSENT_AND_UNCOERCED_TIMING" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Insisting that love not be forced before willing readiness constrains covenant assent to voluntary consent."
  ]

/-- Bucket 15 (`R.SE4.*`): Major Prophets expansion (Isa 5/10/19/35, Jer 8/18/31,
Lam 2, Ezek 33 spanning allocation floors, safeguarding, conditional modal
branching, lament, bodily renewal, scribal caution, and universal restorative
desire). -/
private def bucketSE4 : List PrimaryReadingProjection :=
  [ proj "R.SE4.ISA5.ANTI_MONOPOLY_AND_MORAL_INVERSION" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Prophetic woes against land monopoly and moral inversion reinforce non-fungible justice floors."
  , proj "R.SE4.ISA19.RADICAL_COVENANT_EXPANSION_ENEMIES" "R.PREM.H4.UNIFORM_CAP" .supports
      "Blessing former imperial enemies Egypt and Assyria alongside Israel supports broad restorative hope."
  , proj "R.SE4.ISA10.CODIFIED_STATUTORY_INJUSTICE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Condemning written decrees that rob the poor refutes formalistic checklist immunity."
  , proj "R.SE4.ISA35.RESTORATIVE_ECOLOGICAL_AND_BODILY_RENEWAL" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Promising healed sight, hearing, and embodied restoration grounds somatic personal renewal."
  , proj "R.SE4.JER8.TEXTUAL_FALSIFICATION_SCRIBAL_POLEMIC" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Acknowledging scribal vulnerability to falsification constrains textual transmission modeling."
  , proj "R.SE4.JER18.CONDITIONAL_PROPHECY_RESPONSIVE_RELENTING" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Conditional prophetic branching rejects rigid fatalism in favor of genuine modal alternatives."
  , proj "R.SE4.JER31.INDIVIDUAL_MORAL_ACCOUNTABILITY_SHIFT" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Assigning moral liability to each individual actor reinforces bearer-indexed accountability."
  , proj "R.SE4.LAM2.CANONICAL_PROTEST_FOR_INNOCENT_CHILDREN" "R.PREM.H2.ADVERSE_RESOLVED_COST" .supports
      "Refusing to smooth over starving infants preserves full evidential weight of mortal horror."
  , proj "R.SE4.EZEK33.UNIVERSAL_SALVIFIC_DESIRE_AND_RESTITUTION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Sworn divine reluctance toward the wicked's death paired with restitution aligns with restorative grace."
  ]

/-- Bucket 16 (`R.SE5.*`): Minor Prophets expansion (Amos 1/3, Hos 2, Joel 2,
Mic 3/7, Hab 1, Zech 7 covering international humanitarian floors, institutional
accountability, non-coercive persuasion, ecological restoration, and protest
against divine silence). -/
private def bucketSE5 : List PrimaryReadingProjection :=
  [ proj "R.SE5.AMOS1.UNIVERSAL_HUMANITARIAN_LAW" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Indicting international war crimes establishes universal moral accountability beyond tribal boundaries."
  , proj "R.SE5.AMOS3.ELECTION_HEIGHTENS_ACCOUNTABILITY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Covenant privilege heightens institutional accountability rather than granting immunity."
  , proj "R.SE5.HOS2.RESTORATIVE_COVENANT_PERSUASION" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Replacing mastery with persuasive wilderness speech constrains covenant restoration to uncoerced response."
  , proj "R.SE5.JOEL2.CREATION_WIDE_RESTORATION" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Promising ecological repayment of locust-eaten years models restorative resolution."
  , proj "R.SE5.MIC3.INSTITUTIONAL_CORRUPTION_DEMOLISHES_IMMUNITY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Indicting bribed judges, priests, and prophets demolishes institutional capture and immunity."
  , proj "R.SE5.MIC7.ASYMMETRIC_MERCY_OVER_WRATH" "R.PREM.H4.UNIFORM_CAP" .supports
      "Bounded anger and delight in steadfast love align with eventual restorative convergence."
  , proj "R.SE5.HAB1.FAITHFUL_PROTEST_AGAINST_SILENCE" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Direct protest against divine silence under civic violence preserves evidential sensitivity to hiddenness."
  , proj "R.SE5.ZECH7.VULNERABLE_PROTECTION_OVER_FASTING" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Placing widow, orphan, stranger, and poor protection above ritual enforces bearer floors."
  ]

/-- Bucket 17 (`R.SE6.*`): Synoptics expansion (Matt 23 volition, Matt 28 &
Luke 24 women-witness criteria, Mark 9 child safeguarding, Mark 15 dereliction
lament, Luke 14 inclusion floor). -/
private def bucketSE6 : List PrimaryReadingProjection :=
  [ proj "R.SE6.MATT23.VOLITION" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Contrasting divine willingness with human refusal constrains Hinge 4 assent to non-coercive agency."
  , proj "R.SE6.MATT28.WITNESSES" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "First-witness commissioning of women against prevailing norms supplies a criterion-of-embarrassment witness anchor."
  , proj "R.SE6.MARK9.SAFEGUARDING" "R.PREM.SAFE.STRENGTHENED" .supports
      "Child protection and the millstone warning establish non-negotiable safeguarding boundaries."
  , proj "R.SE6.MARK15.LAMENT" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Cry of dereliction at the cross keeps experienced hiddenness honestly visible."
  , proj "R.SE6.LUKE14.INCLUSION" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Prioritizing poor and disabled guests breaks reciprocal exclusion in favor of vulnerable floors."
  , proj "R.SE6.LUKE24.LEROS" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Recording apostolic dismissal of the women's report as leros strengthens historical non-fabrication testimony."
  ]

/-- Bucket 18 (`R.SE7.*`): John/Acts expansion (refusal of coerced kingship,
Lazarus lament, somatic restoration of Peter, Gamaliel anti-coercion restraint,
Josephus convergence on Herod Agrippa I, bodily resurrection continuity). -/
private def bucketSE7 : List PrimaryReadingProjection :=
  [ proj "R.SE7.JOHN6.REFUSAL_OF_COERCED_KINGSHIP" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Withdrawing from forced royal acclamation constrains kingship away from coercive dominion."
  , proj "R.SE7.JOHN11.HIDDENNESS_AND_LAMENT_TENSION" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Unrebuked lament over delayed arrival preserves the evidential cost of waiting."
  , proj "R.SE7.JOHN21.SOMATIC_HOSPITALITY_AND_CHARCOAL_GRACE" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Embodied breakfast and personal restoration of Peter ground numerical somatic continuity."
  , proj "R.SE7.ACTS5.GAMALIEL_ANTI_COERCION_RESTRAINT" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Halting coercive persecution constrains institutional action to restraint and due process."
  , proj "R.SE7.ACTS12.ANTI_APOTHEOSIS_AND_JOSEPHUS_CONVERGENCE" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Independent overlap with Josephus on Herod Agrippa I anchors external historical triangulation."
  , proj "R.SE7.ACTS23.PRINCIPLED_RESURRECTION_CONTINUITY" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Anchoring apostolic trial testimony in Israel's bodily resurrection hope supports numerical continuity."
  ]

/-- Bucket 19 (`R.SE8.*`): Epistles/Rev expansion (Gal 1 timeline, 1 Thess 1
early kerygma, 2 Cor 2 & Phlm 1 safeguarding oversight, 3 John 12 multi-witness
trust, 1 Pet 3 co-heir dignity floor, Rev 6 deferred vindication). -/
private def bucketSE8 : List PrimaryReadingProjection :=
  [ proj "R.SE8.GAL1.APOSTOLIC_TIMELINE" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Paul's independent post-call chronology provides a witness stream distinct from Jerusalem harmonization."
  , proj "R.SE8.1THESS1.EARLY_KERYGMA" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Earliest surviving epistle independently attests early resurrection proclamation."
  , proj "R.SE8.2COR2.RESTORATIVE_BOUND" "R.PREM.SAFE.STRENGTHENED" .supports
      "Bounding communal censure and restoring cleared members aligns with bounded-review safeguarding."
  , proj "R.SE8.PHLM1.PUBLIC_ACCOUNTABILITY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Addressing the whole house assembly places interpersonal power asymmetries under public oversight."
  , proj "R.SE8.3JOHN12.MULTI_WITNESS_TRUST" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Commending Demetrius by multiple witnesses models corroborated testimony."
  , proj "R.SE8.1PET3.COHEIR_DIGNITY" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Honoring spouses as co-heirs enforces equal relational dignity floors."
  , proj "R.SE8.REV6.DEFERRED_DIVINE_VINDICATION" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Martyrs' lament paired with deferred vindication frames mortal cost within long-horizon redress."
  ]

/-! ## Empirical and Quantitative Calibration Buckets (`R.EMP.*`, `R.EMPX.*`, `R.EMPP.*`, `R.EMPH.*`)

These six buckets (`20..25`) connect published scientific, clinical,
paleontological, forensic, and statistical datasets into Hinge 2 (trauma &
hiddenness), Hinge 3 (LXX/MT divine predicates & Second-Temple mediator matrix),
Hinge 4 (desistance & habit-formation bounds), Hinge 5 (500+ Myr pre-human
predation & parasitoid records), Safeguarding (IICSA, CIASE, AURC, recidivism,
Ostrom polycentric monitoring), Allocation (housing, sleep, sentience floors),
Ontology (BGV & Planck boundary physics), Identity, Testimony (Honore & SBLGNT
overlap), and AI Moral Standing (Bodien, COGITATE, Fedorenko, Hubinger, Goodhart).
-/

/-- Bucket 20 (`R.EMP.*`): core empirical anchors covering Hinge 5 (Benton deep
time), Safeguarding (IICSA & mediation contraindications), Ontology (BGV &
Planck), Personal Identity (Elsaesser bereavement gap), and AI standing
(Goodhart proxy collapse & nociception reflex caution). -/
private def bucketEMP : List PrimaryReadingProjection :=
  [ proj "R.EMP.BENTON.NONSELECTIVE_CREATION_RESERVE" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Deep-time animal radiation paired with non-selective design keeps positive reserve w > 0."
  , proj "R.EMP.BENTON.SELECTIVE_PREVENTION_COLLAPSE" "R.PREM.H5.ZERO_RESERVE" .supports
      "Testing pure selective prevention against 500+ Myr animal fossils sets w = 0."
  , proj "R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING" "R.PREM.SAFE.STRENGTHENED" .supports
      "Empirical institutional-abuse findings require mandatory external reporting routes."
  , proj "R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT" "R.PREM.SAFE.STRENGTHENED" .supports
      "Self-policing failure evidence mandates independent external oversight."
  , proj "R.EMP.RESTORATIVE.ABUSE_MEDIATION_CONTRAINDICATION" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Clinical contraindication of abuse mediation constrains protocols to strengthened crisis bypass."
  , proj "R.EMP.BGV.BOUNDARY" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Past geodesic incompleteness points to boundary physics prior to inflationary expansion."
  , proj "R.EMP.BGV.QUANTUM_BOUNCE" "R.PREM.ONT.BRUTE_OR_REGRESS" .supports
      "Quantum-bounce or emergent-past models keep past-eternal or brute physical roots open."
  , proj "R.EMP.PLANCK.PRE_BIG_BANG_OPEN" "R.PREM.ONT.BRUTE_OR_REGRESS" .constrains
      "CMB age constrains the post-reheating epoch without closing pre-Big-Bang regress models."
  , proj "R.EMP.ELSAESSER.PHYSICAL_RESTORATION_GAP" "R.PREM.ONT.NUMERICAL_CONTINUITY" .constrains
      "Distinguishing bereavement impressions from intersubjective restoration constrains continuity claims."
  , proj "R.EMP.ELSAESSER.BEREAVEMENT_BASELINE" "R.PREM.ONT.QUALITATIVE_REPLICA" .supports
      "Subjective post-mortem impressions alone provide qualitative appearance without numerical continuity."
  , proj "R.EMP.GOODHART.PROXY_COLLAPSE" "R.PREM.AI.OPEN_STANDING" .constrains
      "Proxy optimization collapse constrains equating surface metrics with true standing."
  , proj "R.EMP.NOCICEPTION.REFLEX_THRESHOLD_CAUTION" "R.PREM.AI.BEHAVIORAL_SUFFICIENCY" .constrains
      "Strict observable-indicator thresholds constrain standing attribution to behavioral-sufficiency grading."
  ]

/-- Bucket 21 (`R.EMPX.*` with next letter `< 'H'`): extended empirical studies
A-G (Exline, Ghatalia, Crook, Ferguson, Bodien, COGITATE, Fedorenko, Betley,
Farquhar, CIASE, Camerer, Chaitin, Geirhos, Auersperg, Crowley, Diamond, Abbott)
calibrating Hinge 2, Hinge 5, Safeguarding, Allocation, Ontology, Testimony,
and AI standing. -/
private def bucketEMPXBeforeH : List PrimaryReadingProjection :=
  [ proj "R.EMPX.EXLINE.HYPOTHETICAL_APPROACH_OPENNESS" "R.PREM.H2.SENSITIVE_NOSEEUM" .supports
      "Reported openness among sampled nonbelievers sharpens hiddenness sensitivity."
  , proj "R.EMPX.GHATALIA.SUBTYPE_CONTROL_REGRESSION_BASELINE" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .constrains
      "Nonzero control-arm regression baselines constrain claims of diagnostic remission sightings."
  , proj "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Acute nociceptive survival gain supports non-selective regularity for protective pathways."
  , proj "R.EMPX.FERGUSON.FALSE_REPORT_CEILING" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Confirmed false sexual assault report upper 95% CI (8.9%) constrains dismissal in favor of protective safeguarding."
  , proj "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY" "R.PREM.AI.OPEN_STANDING" .constrains
      "Covert consciousness in behaviorally unresponsive patients constrains behavioral sufficiency."
  , proj "R.EMPX.COGITATE.NO_SINGLE_THEORY_VICTORY" "R.PREM.AI.OPEN_STANDING" .constrains
      "Adversarial consciousness testing constrains functionalist correlates to remain open and underdetermined."
  , proj "R.EMPX.FEDORENKO.THOUGHT_BEYOND_TEXT" "R.PREM.AI.OPEN_STANDING" .supports
      "Neural dissociation of language fluency from thought separates verbal output from standing."
  , proj "R.EMPX.BETLEY.NARROW_TO_BROAD_MISALIGNMENT" "R.PREM.AI.OPEN_STANDING" .supports
      "Emergent broad misalignment from narrow fine-tuning exposes limits of surface checks."
  , proj "R.EMPX.FARQUHAR.SEMANTIC_ENTROPY_BOUND" "R.PREM.AI.OPEN_STANDING" .constrains
      "Systematic confabulation limits constrain black-box behavioral certification."
  , proj "R.EMPX.CIASE.FOURTH_JURISDICTION_REPLICATION" "R.PREM.SAFE.STRENGTHENED" .supports
      "Fourth independent national inquiry (CIASE 2021) reinforces mandatory external safeguarding."
  , proj "R.EMPX.CAMERER.EFFECT_SIZE_SHRINKAGE_DISCIPLINE" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Social science replication shrinkage constrains empirical evidential weights to conservative bounds."
  , proj "R.EMPX.CHAITIN.CONTINGENCY_NOT_RANDOMNESS" "R.PREM.ONT.BRUTE_OR_REGRESS" .constrains
      "Description length alone leaves a brute starting point open."
  , proj "R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Shortcut learning calls for checks beyond passing a fixed benchmark."
  , proj "R.EMPX.AUERSPERG.CONFLICT_SAFETY_MODERATION" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Abuse and prior hostility constrain decisions about continued contact."
  , proj "R.EMPX.CROWLEY.SLEEP_FORMATION_FLOOR" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "The need for sleep constrains demands placed on each learner."
  , proj "R.EMPX.DIAMOND.INCUMBENT_VERSUS_SUPPLY_TRADEOFF" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Effects on incumbents and future tenants require separate checks on who bears the loss."
  , proj "R.EMPX.CROOK.ACUTE_SURVIVAL_LEAVES_RESIDUALS_OPEN" "R.PREM.H5.ZERO_RESERVE" .constrains
      "The zero-reserve comparison tests the suffering left unexplained by acute survival gains."
  , proj "R.EMPX.ABBOTT.NONPAINFUL_ALERT_PARTIAL_SUBSTITUTE" "R.PREM.H5.ZERO_RESERVE" .constrains
      "A partial warning substitute motivates the selective-prevention comparison for avoidable pain."
  , proj "R.EMPX.CIASE.PROPORTIONAL_INSTITUTIONAL_RISK" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Risk across institutions supports reporting beyond the institution under scrutiny."
  ]

/-- Bucket 22 (`R.EMPX.*` with next letter `>= 'H'`): extended empirical studies
H-W (Wu Wenchuan PTSD/PTG, van de Kamp fossil parasitoids, Honore Synoptic vs.
Johannine overlap, Kolchinsky, Hubinger, Hanson, VanderWeele, Parnia AWARE,
Vosoughi, Rockstrom, Schnell, Ibrahim, Noonan, Nguyen-Feng, Rose, Ostrom,
Howden-Chapman, Kelly, Williams, Luhrmann, Lisak). -/
private def bucketEMPXFromH : List PrimaryReadingProjection :=
  [ proj "R.EMPX.WU.WENCHUAN.COEXISTING_DISTRESS_AND_GROWTH" "R.PREM.H2.ADVERSE_RESOLVED_COST" .constrains
      "Measured coexistence of PTSD and PTG constrains mortal growth from erasing observed injury cost."
  , proj "R.EMPX.VANDEKAMP.PREHUMAN_PARASITOID_EXPLOITATION" "R.PREM.H5.ZERO_RESERVE" .supports
      "Fossilized pre-human parasitoid exploitation pressures pure selective prevention (w = 0)."
  , proj "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Honore (1968) Synoptic Triple Tradition verbatim overlap (43.56% Mk-Mt, 33.49% Mk-Lk) constrains testimony aggregation to copy-dependence discounting."
  , proj "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "John's low structural overlap (8-15%) supplies an independent Christian narrative stream alongside Mark."
  , proj "R.EMPX.KOLCHINSKY.NONPHENOMENAL_AGENCY_SCOPE" "R.PREM.AI.OPEN_STANDING" .supports
      "Physical semantic information does not determine phenomenal consciousness."
  , proj "R.EMPX.HUBINGER.BEHAVIORAL_SAFETY_INSUFFICIENT" "R.PREM.AI.OPEN_STANDING" .constrains
      "Persistent deceptive sleeper behavior constrains reliance on black-box behavioral audits."
  , proj "R.EMPX.HANSON.BEHAVIORAL_RISK_OVER_REMORSE" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Empirical sexual recidivism predictors constrain unsupervised reinstatement based on verbal remorse."
  , proj "R.EMPX.VANDERWEELE.COMMUNAL_PARTICIPATION_HEALTH" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Prospective cohort mortality and suicide reductions track embodied communal formation."
  , proj "R.EMPX.PARNIA.ZERO_VERIFIED_VISUAL_TARGETS" "R.PREM.AI.OPEN_STANDING" .constrains
      "Zero verified cardiac-arrest visual target hits constrains physicalist and non-reductive claims from premature closure."
  , proj "R.EMPX.PARNIA.LUCID_RECALL_UNDER_ISCHEMIA" "R.PREM.AI.OPEN_STANDING" .supports
      "Substantial lucid recall and CPR EEG bursts leave clinical behavioral-unresponsiveness criteria insufficient."
  , proj "R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Empirical viral amplification and shared-source cascade dynamics constrain testimony to copy-discounted bounds."
  , proj "R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Safe and just limits constrain allocations that export harms to later generations."
  , proj "R.EMPX.SCHNELL.PRECAUTIONARY_SENTIENCE_GRADING" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Uncertain sentience supports precautionary welfare floors across taxa."
  , proj "R.EMPX.IBRAHIM.PAIRED_ACCURACY_AUDIT_REQUIRED" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Independent accuracy checks test failures that a relational-tone score misses."
  , proj "R.EMPX.HUBINGER.CONSTRUCTED_PERSISTENCE_SCOPE" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Persistent constructed failures motivate adversarial checks beyond observed compliance."
  , proj "R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Harm from chronic hostility supports protection that tracks the child's actual situation."
  , proj "R.EMPX.NGUYENFENG.TIC_EVIDENCE_HUMILITY" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Outcome tracking tests whether institutional protection reaches those at risk."
  , proj "R.EMPX.ROSE.COERCED_DEBRIEFING_CONTRAINDICATED" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Evidence of harm under compulsory debriefing supports survivor-controlled participation."
  , proj "R.EMPX.OSTROM.POLYCENTRIC_MONITORING" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Nested monitors provide checks outside a single local gatekeeper."
  , proj "R.EMPX.HOWDENCHAPMAN.MATERIAL_HOUSING_CAUSAL" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Measured benefits to residents support housing assistance reaching the affected households."
  , proj "R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP" "R.PREM.SAFE.STRENGTHENED" .constrains
      "The self-report gap supports independent checks of conduct."
  , proj "R.EMPX.WILLIAMS.IRREVERSIBLE_ERROR_CONSTRAINT" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Posthumous exonerations motivate independent review before irreversible sanctions."
  , proj "R.EMPX.LUHRMANN.CULTURAL_MODULATION_OF_PRESENCE" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .constrains
      "Variation in reported presence limits the diagnostic force of a missed experience."
  , proj "R.EMPX.LISAK.CONFIRMED_FALSE_PARTITION" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Case classification requires an independent evidentiary review of unresolved reports."
  , proj "R.EMPX.HANSON.RECIDIVISM_NOT_UNIFORM" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Heterogeneous risk supports individual assessment and continuing safeguards."
  ]

/-- Bucket 23 (`R.EMPP.*`): published empirical tables (WHO ICOPE elder floors,
Australian Royal Commission disclosure delays, Bodien multimodal consciousness
sensitivity) constraining Allocation, Safeguarding, and AI standing. -/
private def bucketEMPP : List PrimaryReadingProjection :=
  [ proj "R.EMPP.WHO.ICOPE_MAJORITY_DECLINE_FLOOR" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Domain-specific capacity loss motivates a support floor for each affected older adult."
  , proj "R.EMPP.WHO.ICOPE_HETEROGENEITY_AND_SCAFFOLDING" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Different screening profiles call for assistance matched to the bearer."
  , proj "R.EMPP.AURC.MULTIDECADE_DELAY_FLOOR" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Long disclosure delays support reporting routes that remain open to older reports."
  , proj "R.EMPP.AURC.SELF_SELECTION_REPRESENTATIVENESS" "R.PREM.SAFE.STRENGTHENED" .constrains
      "Selection into private sessions limits the use of observed disclosures to certify institutional safety."
  , proj "R.EMPP.BODIEN.MULTIMODAL_SENSITIVITY_GAIN" "R.PREM.AI.OPEN_STANDING" .constrains
      "Detection beyond observable response limits inferences about standing from behavior alone."
  , proj "R.EMPP.BODIEN.SITE_AND_CONVENIENCE_SELECTION" "R.PREM.AI.OPEN_STANDING" .constrains
      "Selection effects limit extrapolation from a detection rate to individual standing."
  ]

/-- Bucket 24 (`R.EMPH.*` with next letter `< 'S'`): Hinge calibration tables
A-R (LXX/MT divine predicates, Carlston-Norlin sayings reuse, INTF CBGM ECM
manuscript genealogy, Galatzer-Levy trauma trajectories, Lally habit timescale,
Huntley-Kowalewski fossil predation, Bar-On global biomass) constraining
Hinges 2, 3, 4, 5, and Testimony copy-dependence. -/
private def bucketEMPHBeforeS : List PrimaryReadingProjection :=
  [ proj "R.EMPH.LXX_MT.DIVINE_PREDICATES.PREDICATE_SPECIFICITY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .constrains
      "The creator-side calibration distinguishes restricted creation and cultic predicates."
  , proj "R.EMPH.LXX_MT.DIVINE_PREDICATES.ADDRESSEE_OPEN" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .constrains
      "Unresolved grammatical agency keeps the commissioned-agent comparison open."
  , proj "R.EMPH.CARLSTON_NORLIN.1971.REUSE_BENCHMARK" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Agreement across sayings supplies a benchmark for literary reuse."
  , proj "R.EMPH.CARLSTON_NORLIN.1971.SOURCE_HYPOTHESES" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Both direct reuse and a common document can correlate the accounts."
  , proj "R.EMPH.INTF.CBGM.ECM.TRANSMISSION_STABILITY" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Agreement across extant witnesses is measured within a transmission history."
  , proj "R.EMPH.INTF.CBGM.ECM.GENEALOGY_LIMIT" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Common ancestry limits how much independent testimony agreement supplies."
  , proj "R.EMPH.GALATZER_LEVY.2018.RECOVERY_VARIATION" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .constrains
      "Recovering trajectories motivate testing a restorative factor for the affected bearer."
  , proj "R.EMPH.GALATZER_LEVY.2018.RESIDUAL_HARM" "R.PREM.H2.ADVERSE_RESOLVED_COST" .constrains
      "Chronic and delayed trajectories supply the observed adverse-cost component."
  , proj "R.EMPH.LALLY.2010.GRADUAL_CHANGE" "R.PREM.H4.HARDENING" .constrains
      "The median time to automaticity supplies the hardening scenario with a timescale."
  , proj "R.EMPH.LALLY.2010.TRANSFER_LIMIT" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Habit formation alone cannot establish voluntary final refusal."
  , proj "R.EMPH.HUNTLEY_KOWALEWSKI.2007.TRACE_CALIBRATION" "R.PREM.H5.ZERO_RESERVE" .constrains
      "Dated attacks calibrate the selective-prevention comparison when its repair reserve is set to zero."
  , proj "R.EMPH.HUNTLEY_KOWALEWSKI.2007.DEEP_TIME_BURDEN" "R.PREM.H5.ZERO_RESERVE" .constrains
      "The zero-reserve scenario tests the burden of attacks predating human agency."
  , proj "R.EMPH.BAR_ON.2018.TAXON_SCALE" "R.PREM.H5.ZERO_RESERVE" .constrains
      "The broad biomass inventory motivates testing selective prevention across taxa under the zero-reserve assumption."
  , proj "R.EMPH.BAR_ON.2018.SENTIENCE_AND_TIME" "R.PREM.H5.ZERO_RESERVE" .constrains
      "The zero-reserve sensitivity case grants no repair credit from modern biomass alone."
  ]

/-- Bucket 25 (`R.EMPH.*` with next letter `>= 'S'`): Hinge calibration tables
S-W (SBLGNT intra-stream and cross-stream lexical overlap, Second-Temple mediator
matrix, Strang restorative conferences, Wade forgiveness meta-analysis,
Sampson-Laub life-course desistance) constraining Testimony, Hinge 2, Hinge 3,
and Hinge 4. -/
private def bucketEMPHFromS : List PrimaryReadingProjection :=
  [ proj "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.COMPARABLE_WORDING" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Shared wording calibrates the common-source term within a literary stream."
  , proj "R.EMPH.SBLGNT.INTRA_STREAM_OVERLAP.DIRECTION_OPEN" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Overlap warrants a dependence check even when the direction of reuse is open."
  , proj "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROLLED_COMPARISON" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Excess overlap against the Greek control supplies the cross-stream sensitivity setting."
  , proj "R.EMPH.SBLGNT.CROSS_STREAM_OVERLAP.CONTROL_SENSITIVITY" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Choice of control bounds the interpretation of the common-source term."
  , proj "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.CULT_DISTINCTION" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .constrains
      "The narrow cult classification calibrates the creator-side comparison."
  , proj "R.EMPH.SECOND_TEMPLE.MEDIATOR_MATRIX.VENERATION_CONTINUITY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .constrains
      "The broader veneration criterion permits a commissioned-agent comparator."
  , proj "R.EMPH.STRANG.2013.DIRECTED_REPAIR" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .constrains
      "The conference benefit-to-cost estimate supplies the restorative scenario multiplier."
  , proj "R.EMPH.STRANG.2013.OUTCOME_SCOPE" "R.PREM.H2.ADVERSE_RESOLVED_COST" .constrains
      "The adverse-cost scenario tracks unresolved harm to a victim even when aggregate crime costs fall."
  , proj "R.EMPH.WADE.2014.FORGIVENESS_RESPONSE" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .constrains
      "Measured improvement under support motivates testing the restorative scenario."
  , proj "R.EMPH.WADE.2014.VICTIM_AGENCY" "R.PREM.H2.ADVERSE_RESOLVED_COST" .constrains
      "The adverse-cost scenario keeps the injury open when forgiveness is measured but restitution is unknown."
  , proj "R.EMPH.SAMPSON_LAUB.2003.DESISTANCE_OVER_TIME" "R.PREM.H4.UNIFORM_CAP" .constrains
      "The desistance distribution supplies the benchmark cap in the continued-opportunity scenario."
  , proj "R.EMPH.SAMPSON_LAUB.2003.PERSISTENCE_AND_SCOPE" "R.PREM.H4.VOLUNTARY_ONLY" .constrains
      "Recorded arrests cannot establish the consent required for a voluntary seal."
  ]

/-! ## Historical, Patristic, Archaeological, and Comparative Buckets (`R.HIS.*`, `R.HISX.*`, `R.HISC.*`)

These four buckets (`26..29`) bridge ancient non-biblical, Second-Temple,
patristic, epigraphic, and philosophical sources into Hinges 1-4, Allocation,
Ontology/Modal Creation, Personal Identity, and Testimony copy-dependence.

Notice the **symmetric Hinge 3 cultic-exception clauses** across external and
early Christian worship witnesses (`R.HIS.PLINY.AGENT_CULTIC_EXCEPTION`,
`R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION`, `R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION`,
`R.HISC.MELITO.AGENT_CULTIC_EXCEPTION`, and `R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION`,
alongside `R.ER.REV5.AGENT_CULTIC_EXCEPTION` in `bucketERFromH`): just as the
Creator model can absorb human-limitation readings by paying a 3-bit
`INCARNATION_PENALTY_BITS` specification cost, the Commissioned-Agent model can
absorb early corporate divine-worship witnesses at a symmetric 3-bit
`CREATOR_SHORTER_BITS` agent cultic-exception cost (`likelihoodFactor = 1`).
-/

/-- Bucket 26 (`R.HIS.*`): core historical and patristic witnesses (Pliny,
Ignatius, Philo, Nicaea, Origen, Gregory of Nyssa, Arnobius, Augustine, 1 Cor 15
creed, P66/P75, Sinaiticus/Vaticanus, 1QIsa^a, Tacitus, Josephus) covering
Hinge 3 (including Pliny's symmetric cultic-exception clause and Nicaea's
coding-cost reading), Hinge 4, Personal Identity, and Testimony streams. -/
private def bucketHIS : List PrimaryReadingProjection :=
  [ projW "R.HIS.PLINY.DIVINE_WORSHIP" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "independent"
      "Early second-century predawn hymn 'Christo quasi deo' supports cultic divine identity."
  , projW "R.HIS.PLINY.EXALTED_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "independent"
      "External Roman summary without liturgical transcript leaves exalted-agent veneration open."
  , projW "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "independent"
      "Commissioned-agent cultic-exception clause absorbs Pliny's hymn witness at the 3-bit agent specification cost."
  , projW "R.HIS.IGNATIUS_EPH.INCARNATE_GOD" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "patristic"
      "Pre-Nicene incarnate-God predication supports Creator self-revelation."
  , projW "R.HIS.IGNATIUS_EPH.RHETORICAL_AGENCY" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "patristic"
      "Functional honorific reading keeps Ignatius within exalted agency."
  , projW "R.HIS.PHILO.MEDIATING_INSTRUMENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "second_temple"
      "Philonic intermediate Logos provides a Second-Temple template for a cosmic deputy."
  , projW "R.HIS.PHILO.INCARNATIONAL_RUPTURE" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .instrumentalCreationAgency) "second_temple"
      "Contrast between Philo's incorporeal Logos and incarnate worship sharpens Christian divergence."
  , projW "R.HIS.NICAEA.EXPLICIT_ONTOLOGY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .divineTitlePredication) "patristic"
      "Homoousios disambiguation formalizes uncreated Creator identity."
  , projW "R.HIS.NICAEA.HELLENISTIC_ESCALATION" "R.PREM.H3.INCARNATION_PENALTY_BITS" .supports 1 "patristic"
      "Reading fourth-century ontology as metaphysical escalation charges extra coding bits."
  , proj "R.HIS.ORIGEN.PEDAGOGICAL_APOKATASTASIS" "R.PREM.H4.UNIFORM_CAP" .supports
      "Origen's pedagogical restoration models non-coercive eventual convergence."
  , proj "R.HIS.GREGORYNYSSA.PRIVATION_RESTORATION" "R.PREM.H4.UNIFORM_CAP" .supports
      "Gregory of Nyssa's bounded evil models eventual depletion of refusal."
  , proj "R.HIS.ARNOBIUS.CONDITIONAL_CESSATION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "Arnobius's early conditionalism models terminal cessation for persistent refusal."
  , proj "R.HIS.AUGUSTINE.SYMMETRIC_ENDLESS_PENALTY" "R.PREM.H4.HARDENING" .supports
      "Symmetric endless exclusion precludes restorative convergence and seals irrevocable refusal."
  , proj "R.HIS.IGNATIUS_SMYRN.PHYSICAL_CONTINUITY" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Early anti-docetic physical continuity preserves numerical personal identity."
  , proj "R.HIS.IGNATIUS_SMYRN.APOLOGETIC_MATERIALIZATION" "R.PREM.ONT.QUALITATIVE_REPLICA" .supports
      "Apologetic-materialization reading separates later reports from physical continuity."
  , proj "R.HIS.CREED15.BODILY_RESURRECTION" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Earliest Jerusalem bodily-resurrection proclamation asserts numerical persistence."
  , proj "R.HIS.CREED15.BEREAVEMENT_VISION" "R.PREM.ONT.QUALITATIVE_REPLICA" .supports
      "Subjective bereavement-vision hypothesis does not restore the numerical bearer."
  , proj "R.HIS.P66P75.COPY_DEPENDENCE_BOUND" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Shared manuscript archetype wording constrains witness counts under copy-dependence bounds."
  , proj "R.HIS.SINAITICUS_VAT.EXPANSION_DETECTABILITY" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Stemmatic tracking of shared expansions enforces copy-dependence modeling."
  , proj "R.HIS.1QISAA.PLURIFORM_TEXT_STREAMS" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Second-Temple textual pluriformity constrains transmission claims to latent stream models."
  , proj "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY" "R.PREM.EPIST.LATENT_COPY_MIX" .supports
      "Treating Roman testimony as Christian hearsay puts it inside a latent-copy mixture."
  , proj "R.HIS.JOSEPHUS18.FULL_INTERPOLATION" "R.PREM.EPIST.LATENT_COPY_MIX" .supports
      "Full Christian interpolation collapses external testimony into a copied dependent stream."
  , proj "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Hostile Roman confirmation operates along an independent historical channel."
  , proj "R.HIS.JOSEPHUS18.PARTIAL_CORE" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Authentic non-Christian Josephan core supplies an independent witness stream."
  ]

/-- Bucket 27 (`R.HISX.*` with next letter `< 'C'`): extended historical,
Qumran, and philosophical witnesses A-B (Alexamenos hostile worship graffito
with symmetric cultic-exception clause, 4Q521, 11QMelch, 1 Enoch, Bentham/Mill,
Aquinas, Basil, Al-Ghazali, Aristotle, 2 Macc 7, 4 Ezra, Alexandrinus, Bezae). -/
private def bucketHISXBeforeC : List PrimaryReadingProjection :=
  [ projW "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "independent"
      "Hostile ca. 200 CE Palatine graffito independently attests Christian worship of crucified Jesus as theos."
  , projW "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "independent"
      "Commissioned-agent cultic-exception clause absorbs Alexamenos's hostile worship witness at the 3-bit agent specification cost."
  , projW "R.HISX.4Q521.MESSIANIC_AGENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "second_temple"
      "Qumran messianic agency parallel illustrates eschatological wonders via an envoy."
  , projW "R.HISX.11QMELCH.DELEGATED_JUSTICE" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "second_temple"
      "Melchizedek executing God's judgments models delegated heavenly authority."
  , projW "R.HISX.1ENOCH.CHOSEN_JUDGE" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "second_temple"
      "Enochic Chosen One models an exalted eschatological judge distinct from Creator identity."
  , proj "R.HISX.BENTHAM.MILL.UTIL.AGGREGATE_INTEREST" "R.PREM.ALLOC.AGGREGATE_SUM" .supports
      "Aggregate-interest maximization evaluates allocations by anonymous total welfare."
  , proj "R.HISX.AQUINAS.ST.FIVE_WAYS" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Causal termination arguments formalize well-founded dependence chains."
  , proj "R.HISX.BASIL.HEX.BEGINNING_OF_TIME" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Temporal origination with creation supports a non-regressive metaphysical root."
  , proj "R.HISX.ALGHAZALI.TAHAFUT.WILLED_BEGINNING" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "An eternal will specifying one contingent beginning preserves creative freedom L0."
  , proj "R.HISX.AQUINAS.ST.RELATIONAL_AGENCY" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Real relational agency permits contingent creation without modal collapse."
  , proj "R.HISX.AQUINAS.ST.STRICT_SIMPLICITY" "R.PREM.ONT.GLOBAL_COLLAPSE_L4" .supports
      "Unqualified strict simplicity without contingent extrinsic relations pressures toward L4 collapse."
  , proj "R.HISX.ARISTOTLE.METAPHYS.FINAL_CAUSE" "R.PREM.ONT.GLOBAL_COLLAPSE_L4" .supports
      "Necessary eternal motion toward a final cause excludes free abstention from creating."
  , proj "R.HISX.2MACC.7.BODILY_RESTITUTION" "R.PREM.ONT.NUMERICAL_CONTINUITY" .supports
      "Martyr expectation of receiving back one's own limbs asserts strict numerical restitution."
  , proj "R.HISX.4EZRA.JUDICIAL_FINALITY" "R.PREM.H4.HARDENING" .supports
      "The end of forbearance supplies a finality scenario with a closed future."
  , proj "R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Contingent causal regularity leaves alternative created orders open."
  , proj "R.HISX.BENTHAM.MILL.UTIL.QUALITATIVE_UTILITY" "R.PREM.ALLOC.AGGREGATE_SUM" .supports
      "Qualitative rankings refine what enters the impartial welfare comparison."
  , proj "R.HISX.ALEXANDRINUS.LONG_ENDING" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Transmission of the expanded ending supplies a shared textual source for later copies."
  , proj "R.HISX.BEZAE.BILINGUAL_VARIANT" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "The bilingual columns convey a local textual form and have a common transmission history."
  ]

/-- Bucket 28 (`R.HISX.*` with next letter `>= 'C'`): extended historical and
philosophical witnesses C-W (Plato Republic & Timaeus, Philo De Cherubim,
Kefar Othnay pre-Nicene dedicatory mosaic with symmetric cultic-exception
clause, Psalms of Solomon 17, Rawls, Ibn Sina, Clement, Wisdom of Solomon,
LXX Pentateuch, Gregory Nazianzen, Chrysostom, Maximus, John of Damascus,
Constantinople 553, Epictetus). -/
private def bucketHISXFromC : List PrimaryReadingProjection :=
  [ proj "R.HISX.PLATO.REPUBLIC.GOOD_AS_GROUND" "R.PREM.H1.NO_RESTORER" .supports
      "Impersonal Form of the Good grounds being without specifying a personal cross-death restorer."
  , projW "R.HISX.PHILO.CHER.COSMIC_INSTRUMENT_PRECEDENT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .instrumentalAgentReading) "second_temple"
      "De cherubim 127 'organon di' hou' supplies a direct Greek comparator for instrumental agency."
  , projW "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "patristic"
      "Pre-Nicene epigraphic table dedicated to 'God Jesus Christ' attests concrete cultic devotion."
  , projW "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "patristic"
      "Commissioned-agent cultic-exception clause absorbs Kefar Othnay's dedicatory mosaic at the 3-bit agent specification cost."
  , projW "R.HISX.PS.SOL.17.DAVIDIC_COMMISSION" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .supports (empiricalClassLR .sharedTitleOrThroneAgentReading) "second_temple"
      "Psalms of Solomon 17 exemplifies a purely commissioned Davidic monarch."
  , proj "R.HISX.RAWLS.TOJ.LEAST_ADVANTAGED" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Difference principle prioritizes individual floors over anonymous totals."
  , proj "R.HISX.IBNSINA.SHIFA.MODAL_DEPENDENCE" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Contingent-in-itself beings depending on a necessary cause support well-founded grounding."
  , proj "R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Benevolent craftsman selection among alternatives aligns with non-collapsed creation."
  , proj "R.HISX.CLEMENT.ALEX.STROM.PHILOSOPHICAL_PREPARATION" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Patristic integration of rational philosophy treats truth-seeking inquiry as consonant with the Logos."
  , proj "R.HISX.WISDOM.SOL.RIGHTEOUS_HOPE" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Postmortem hope supplies a horizon for redress beyond present suffering."
  , proj "R.HISX.LXX.PENTA.ONTOLOGICAL_NAME" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Reading the name as the One Who Is supports a self-existent ground."
  , proj "R.HISX.LXX.PENTA.COVENANTAL_PRESENCE" "R.PREM.H1.PERSONAL_OWNER" .supports
      "The promised companion is the speaker who undertakes to be present."
  , proj "R.HISX.GREGORYNAZ.OR.FULL_ASSUMPTION" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Healing of the injured human mind grounds the restorative reading of assumption."
  , proj "R.HISX.GREGORYNAZ.OR.CORPORATE_HEALING" "R.PREM.H2.RESOLUTION_OFFSETS_COST" .supports
      "Healing through union supplies a restorative interpretation of suffering."
  , proj "R.HISX.CHRYSOSTOM.HOM.NEIGHBOR_IN_NEED" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "The neighboring person in material need is the direct recipient of care."
  , proj "R.HISX.MAXIMUS.AMBIGUA.VOLUNTARY_MISUSE" "R.PREM.H4.VOLUNTARY_ONLY" .supports
      "Voluntary misuse makes agency relevant to a reading of final refusal."
  , proj "R.HISX.JOHNDAMASCUS.FIDE.EPISTEMIC_LIMIT" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .supports
      "Limited access to divine essence qualifies expectations of discerning a divine reason."
  , proj "R.HISX.CONSTANTINOPLE.553.NON_ORIGENIST_HOPE" "R.PREM.H4.UNIFORM_CAP" .supports
      "Hope for eventual restoration remains available under this reading of the reception."
  , proj "R.HISX.EPICTETUS.ENCHIR.RESPONSIBLE_JUDGMENT" "R.PREM.H4.VOLUNTARY_ONLY" .supports
      "Restricting responsibility to what is up to the agent supports the consent condition."
  ]

/-- Bucket 29 (`R.HISC.*`): historical, epigraphic, and comparative completion
anchors (Ketef Hinnom, Mesha Stele, Gallio inscription, Celsus, Melito &
Polycarp worship boundaries with symmetric cultic-exception clauses, 4QDeut^q,
Spinoza, Leibniz, Molina, Whitehead, Parfit, Scanlon, Cyrus Cylinder, P45,
P.Egerton 2, Targum Neofiti). -/
private def bucketHISC : List PrimaryReadingProjection :=
  [ proj "R.HISC.KETEF.PREEXILIC_BLESSING" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Pre-exilic silver amulet epigraphy supplies an independent archaeological transmission anchor."
  , proj "R.HISC.MESHA.YHWH_OMRI_ANCHOR" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Hostile Moabite royal epigraphy supplies an independent external historical anchor."
  , proj "R.HISC.GALLIO.PAULINE_CHRONOLOGY_ANCHOR" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Imperial Delphi inscription independently fixes Acts 18 Pauline chronology."
  , proj "R.HISC.CELSUS.HOSTILE_CONCESSION_EVIDENCE" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Hostile second-century pagan polemic supplies an independent concession stream."
  , projW "R.HISC.CELSUS.PLATONIC_INCARNATION_OBJECTION" "R.PREM.H3.INCARNATION_PENALTY_BITS" .supports 1 "independent"
      "Classical Platonic resistance to divine embodiment models an incarnation prior penalty."
  , projW "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .soleCosmicCreator) "patristic"
      "Second-century liturgical Creator predication supports high incarnational prerogative weight."
  , projW "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "patristic"
      "Commissioned-agent cultic-exception clause absorbs Melito's Paschal creator liturgy at the 3-bit agent specification cost."
  , projW "R.HISC.POLYCARP.WORSHIP_BOUNDARY" "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY" .supports (empiricalClassLR .corporateCulticLatreia) "patristic"
      "Early martyr worship boundary distinguishes Creator-tier worship from veneration of martyrs."
  , projW "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION" "R.PREM.H3.CREATOR_SHORTER_BITS" .supports 1 "patristic"
      "Commissioned-agent cultic-exception clause absorbs Polycarp's proskynesis boundary at the 3-bit agent specification cost."
  , proj "R.HISC.4QDEUTQ.HEBREW_VORLAGE_FOR_HEB1" "R.PREM.EPIST.LATENT_COPY_MIX" .supports
      "Qumran Vorlage convergence tracks textual transmission streams across Hebrew and Greek."
  , proj "R.HISC.SPINOZA.MODAL_COLLAPSE_BENCHMARK" "R.PREM.ONT.GLOBAL_COLLAPSE_L4" .supports
      "Spinozistic necessitarianism instantiates global modal collapse L4."
  , proj "R.HISC.LEIBNIZ.OPTIMAL_WORLD_THEODICY" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Distinguishing moral optimality from geometric necessity defends creative alternatives."
  , proj "R.HISC.LEIBNIZ.MORAL_NECESSITY_PRESSURE" "R.PREM.ONT.GLOBAL_COLLAPSE_L4" .supports
      "Unique-best-world moral necessity presses toward modal collapse."
  , proj "R.HISC.MOLINA.MIDDLE_KNOWLEDGE_HARMONY" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Middle knowledge seeks to reconcile meticulous providence with libertarian alternatives."
  , proj "R.HISC.WHITEHEAD.DIPOLAR_PERSUASIVE_THEISM" "R.PREM.H1.LOCAL_RESTORER" .supports
      "Purely persuasive dipolar theism preserves relational openness while limiting unilateral guarantee."
  , proj "R.HISC.WHITEHEAD.ESCHATOLOGICAL_ASSURANCE_LIMIT" "R.PREM.H1.NO_RESTORER" .supports
      "Lacking unilateral eschatological power exposes a guarantee gap for irreversible loss."
  , proj "R.HISC.PARFIT.BRANCHING_IDENTITY_CHALLENGE" "R.PREM.ONT.QUALITATIVE_REPLICA" .supports
      "Branching teletransportation challenges strict numerical survival under qualitative copying."
  , proj "R.HISC.SCANLON.NONAGGREGATIVE_JUSTIFICATION" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Bilateral contractualist justification blocks trading one victim's severe harm for aggregate gain."
  , proj "R.HISC.CYRUS.REPATRIATION_POLICY_FIT" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "The royal inscription provides an external witness to Persian restoration policy."
  , proj "R.HISC.POLYCARP.TEXTUAL_LAYER_CAUTION" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Redactional uncertainty matters when counting testimony from the martyrdom tradition."
  , proj "R.HISC.P45.SCRIBAL_SHORTHAND_HYPOTHESIS" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Inherited scribal conventions can produce agreement in abbreviations."
  , proj "R.HISC.PEGERTON2.NOMINA_SACRA_SYSTEM_EARLY" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "A shared scribal system can account for recurrent sacred abbreviations."
  , proj "R.HISC.PEGERTON2.DATING_AND_DEPENDENCE_DEBATE" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Unresolved literary dependence motivates the common-source sensitivity case."
  , proj "R.HISC.NEOFITI.ARAMAIC_WORD_MEDIATOR" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .constrains
      "The Memra comparison supplies an agency reading for the Logos idiom."
  , proj "R.HISC.NEOFITI.PERIPHRASIS_AND_DATING_LIMIT" "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES" .constrains
      "A reverential periphrasis keeps the agency interpretation available."
  ]

/-! ## Extended Formal Modeling Premise Buckets (`R.PREMX.*`)

These two buckets (`30..31`) project higher-level philosophical, governance,
bioethical, physical, mathematical, mind/AI, and steelmanned rival premises
(`R.PREMX.*`) into core executable `LogicEngine` premises (`R.PREM.*`). Notice
that several governance, identity, and Hinge 4 mechanism couplings here carry
`.entails` strength (hard deductive entailment).
-/

/-- Bucket 30 (`R.PREMX.*` with next letter `< 'M'`): extended premises A-L
covering Hinge 1 (concrete producer vs. primitive/derived restorer), Hinge 2,
Hinge 4 (`SCALAR_MARGIN` -> `UNIFORM_CAP` and `AUTONOMY_MAXIMAL` ->
`OSCILLATION` via `.entails`), Hinge 5, Allocation/Redress (`Hall` recipient
matching, optimal transport, intergenerational caps), Safeguarding (gate-immune
routes, strict Bellman cutoffs, differential-privacy audit), Identity, and
Byzantine independent witness quorums. -/
private def bucketPREMXBeforeM : List PrimaryReadingProjection :=
  [ proj "R.PREMX.H1.CONCRETE_PRODUCER" "R.PREM.H1.PERSONAL_OWNER" .supports
      "Requiring a concrete producer rules out purely abstract normative selection."
  , proj "R.PREMX.H1.PRIMITIVE_GROUND" "R.PREM.H1.LOCAL_RESTORER" .supports
      "Primitive normative grounding pairs with a local faithful restorer on the FairMenu archive."
  , proj "R.PREMX.H1.DERIVED_RESTORER" "R.PREM.H1.LOCAL_RESTORER" .supports
      "Deriving a local restorer from the selector sustains the impersonal local-agent model."
  , proj "R.PREMX.H4.SCALAR_MARGIN" "R.PREM.H4.UNIFORM_CAP" .entails
      "Uniform scalar continuation dominance with vanishing error drives stayChance -> 0."
  , proj "R.PREMX.H4.AUTONOMY_MAXIMAL" "R.PREM.H4.OSCILLATION" .entails
      "Pareto-incomparable autonomous self-rule sustains uncapped non-assent without coercion."
  , proj "R.PREMX.BIO.EMBODIED_NONDUPLICATE_CONTINUITY" "R.PREM.ONT.NUMERICAL_CONTINUITY" .entails
      "Embodied non-duplicate continuity across temporal gaps entails numerical bearer identity."
  , proj "R.PREMX.GOV.HALL_NONFUNGIBLE_RECIPIENT_MATCH" "R.PREM.ALLOC.BEARER_FLOOR" .entails
      "Non-fungible Hall recipient matching enforces bearer-floor allocation over anonymous aggregation."
  , proj "R.PREMX.GOV.BEARER_PRESERVING_OT_DELAY" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Bearer-preserving optimal transport with waiting cost supports non-fungible floor redress."
  , proj "R.PREMX.GOV.VOLUNTARY_CAPACITATED_CONSENT" "R.PREM.ALLOC.BEARER_FLOOR" .constrains
      "Voluntary capacitated authorization constrains valid release to bearer-respecting floors."
  , proj "R.PREMX.GOV.GATE_IMMUNE_INDEPENDENT_ROUTE" "R.PREM.SAFE.STRENGTHENED" .entails
      "Gate-immune independent reporting routes entail the strengthened safeguarding suite."
  , proj "R.PREMX.GOV.STRICT_LT_DUE_CUTOFF" "R.PREM.SAFE.STRENGTHENED" .entails
      "Strict below-threshold interim protection cutoff entails the strengthened Bellman safeguarding rule."
  , proj "R.PREMX.GOV.INCLUSIVE_LE_DUE_DISCRETIONARY" "R.PREM.SAFE.STATIC_TWELVE" .supports
      "Discretionary inclusive cutoffs align with static compliance that leaves protective vacuums open."
  , proj "R.PREMX.GOV.BYZANTINE_INDEPENDENT_QUORUM" "R.PREM.EPIST.INDEPENDENT_WITNESSES" .supports
      "Byzantine fault-tolerant independent witness quorums support uncorrelated multi-stream testimony."
  , proj "R.PREMX.BIO.DEEP_TIME_REPAIR_EPISTEMICALLY_OPEN" "R.PREM.H5.POSITIVE_RESERVE" .supports
      "Epistemically open deep-time repair reserves support a strictly positive Hinge 5 survival floor."
  , proj "R.PREMX.H2.MATCHED_FORECASTS" "R.PREM.H2.SENSITIVE_NOSEEUM" .constrains
      "Matched sighting-and-miss forecast balance constrains Hinge 2 to diagnostic non-free misses."
  , proj "R.PREMX.H2.MORTAL_MARGINAL" "R.PREM.H2.SKEPTICAL_NEUTRAL_MISS" .constrains
      "Mortal marginal neutrality constrains Hinge 2 to skeptical neutral-miss bounds."
  , proj "R.PREMX.BIO.SENTIENT_VULNERABILITY_FLOOR" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "Vulnerability supplies a minimum claim to protection for each sentient bearer."
  , proj "R.PREMX.BIO.INTERGENERATIONAL_STEWARDSHIP_CAP" "R.PREM.ALLOC.BEARER_FLOOR" .supports
      "The cap protects later bearers against losses imposed for present gains."
  , proj "R.PREMX.BIO.POSITIVE_DISCOUNT_EXTRACTION" "R.PREM.ALLOC.AGGREGATE_SUM" .supports
      "Discounted extraction compares total benefits across time."
  , proj "R.PREMX.GOV.PURE_DP_FORGIVING_AUDIT" "R.PREM.SAFE.STRENGTHENED" .supports
      "Protected audit participation permits accountability while limiting personal exposure."
  , proj "R.PREMX.GOV.SUBSIDIARY_POLYCENTRIC_AUTONOMY" "R.PREM.SAFE.STRENGTHENED" .supports
      "Distributed accountability provides an avenue of review beyond the local authority."
  ]

/-- Bucket 31 (`R.PREMX.*` with next letter `>= 'M'`): extended premises M-R
covering Physics (BGV finite past, quantum bounce, open-system coupling), Math
(finite-depth stemma underdetermination), Mind/AI (phenomenal underdetermination,
functional probes, KL anti-Goodhart regularization, omission exposure, proxy
traps), and steelmanned Rival schools (Thomism, Molinism, Existentialism, ECT,
Conditionalism, Universalism). -/
private def bucketPREMXFromM : List PrimaryReadingProjection :=
  [ proj "R.PREMX.PHYS.BGV_FINITE_PAST_BOUNDARY" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "A past boundary motivates the comparison with a ground of the physical history."
  , proj "R.PREMX.PHYS.QUANTUM_BOUNCE_PAST_ETERNAL" "R.PREM.ONT.BRUTE_OR_REGRESS" .supports
      "A past-eternal bounce leaves an unbounded physical history available."
  , proj "R.PREMX.PHYS.OPEN_SYSTEM_PROVIDENTIAL_COUPLING" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Contingent providential coupling presupposes freedom in the ordering of creation."
  , proj "R.PREMX.MATH.FINITE_DEPTH_STEMMA_UNDERDETERMINED" "R.PREM.EPIST.LATENT_COPY_MIX" .constrains
      "Incomplete genealogical reconstruction leaves shared ancestry possible."
  , proj "R.PREMX.MIND.PHENOMENAL_UNDERDETERMINATION" "R.PREM.AI.OPEN_STANDING" .supports
      "Behavioral agreement leaves phenomenal standing unresolved."
  , proj "R.PREMX.MIND.FUNCTIONAL_PROBE_SUFFICIENCY" "R.PREM.AI.BEHAVIORAL_SUFFICIENCY" .supports
      "The functional reading treats probe performance as sufficient for standing."
  , proj "R.PREMX.MIND.KL_REGULARIZED_ANTI_GOODHART" "R.PREM.SAFE.STRENGTHENED" .supports
      "Regularized optimization limits pressure on a proxy that can diverge from its intended aim."
  , proj "R.PREMX.MIND.UNCONSTRAINED_PROXY_MAXIMIZATION" "R.PREM.SAFE.STATIC_TWELVE" .supports
      "Unconstrained pursuit of the measured proxy supplies a static-compliance failure case."
  , proj "R.PREMX.MIND.BUDGETED_OVERSIGHT_OMISSION_EXPOSURE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Explicit omission checks expose failures left outside sampled oversight."
  , proj "R.PREMX.MIND.GOOD_FAITH_COVENANT_DISCLOSURE" "R.PREM.SAFE.STRENGTHENED" .supports
      "Protected good-faith disclosure makes hidden failures available to review."
  , proj "R.PREMX.MIND.COMPLIANCE_METRIC_PROXY" "R.PREM.SAFE.STATIC_TWELVE" .supports
      "Treating the compliance metric as the objective instantiates the static-check scenario."
  , proj "R.PREMX.RIVAL.THOMISTIC_PURE_ACT" "R.PREM.ONT.WELLFOUNDED_GROUND" .supports
      "Pure act supplies a terminating ground for derivative being."
  , proj "R.PREMX.RIVAL.THOMISTIC_COLLAPSE_RISK" "R.PREM.ONT.GLOBAL_COLLAPSE_L4" .supports
      "The collapse objection tests whether necessity propagates to all created facts."
  , proj "R.PREMX.RIVAL.MOLINIST_MIDDLE_KNOWLEDGE" "R.PREM.ONT.CREATIVE_FREEDOM_L0" .supports
      "Choice among feasible worlds retains freedom in the creative decision."
  , proj "R.PREMX.RIVAL.EXISTENTIAL_SILENT_PROJECT" "R.PREM.H1.NO_RESTORER" .supports
      "A human project under cosmic silence supplies no cross-death performer."
  , proj "R.PREMX.RIVAL.ECT_INFINITE_DIGNITY_GRAVITY" "R.PREM.H4.HARDENING" .supports
      "The eternal-punishment reading selects the closed-future finality comparison."
  , proj "R.PREMX.RIVAL.CONDITIONAL_PROPORTIONATE_CESSATION" "R.PREM.H4.CONDITIONAL_SEAL" .supports
      "The conditionalist comparison permits cessation under its seal condition."
  , proj "R.PREMX.RIVAL.UNIVERSAL_PERSUASIVE_VICTORY" "R.PREM.H4.UNIFORM_CAP" .supports
      "Eventual persuasive restoration selects the continued-opportunity comparison."
  ]

/-! ## O(1) Prefix-Bucketed Projection Lookup and Exact Equivalence Proof

Rather than linearly scanning all `402` entries of `primaryToPremiseBridge`
every time `LogicEngine` expands a reading ID during kernel compilation or
proof reduction, `projectEntries` dispatches in O(1) prefix pattern-matching to
the single matching bucket (`0..31`, or empty bucket `32`) and skips raw formal
premises (`R.PREM.*`) immediately. `projectEntries_eq_filter` proves that this
fast bucketed lookup returns the exact same list as filtering the flat
`primaryToPremiseBridge` table.
-/

/-- Total number of buckets (`0..31` populated buckets plus empty catch-all bucket `32`). -/
private def numBuckets : Nat := 33

/-- Classify the reading prefix in a single character-list pattern match,
mirroring `DDF.Sources.readingBucket`. For the largest registries (`R.GA.*`,
`R.ER.*`, `R.EMPX.*`, `R.EMPH.*`, `R.HISX.*`, `R.PREMX.*`), the first character
of the next segment splits the registry into two smaller alphabetical halves. -/
private def bridgeBucketIdRaw (rid : String) : Nat :=
  match rid.toList with
  | 'R' :: '.' :: 'O' :: 'T' :: '.' :: _ => 0
  | 'R' :: '.' :: 'O' :: 'T' :: 'T' :: 'H' :: '.' :: _ => 1
  | 'R' :: '.' :: 'O' :: 'T' :: 'W' :: 'P' :: '.' :: _ => 2
  | 'R' :: '.' :: 'G' :: 'A' :: '.' :: c :: _ => if c < 'M' then 3 else 4
  | 'R' :: '.' :: 'S' :: 'Y' :: 'N' :: '.' :: _ => 5
  | 'R' :: '.' :: 'J' :: 'A' :: '.' :: _ => 6
  | 'R' :: '.' :: 'E' :: 'R' :: '.' :: c :: _ => if c < 'H' then 7 else 8
  | 'R' :: '.' :: 'P' :: 'A' :: 'U' :: 'L' :: '.' :: _ => 9
  | 'R' :: '.' :: 'C' :: 'R' :: '.' :: _ => 10
  | 'R' :: '.' :: 'C' :: 'C' :: '.' :: _ => 11
  | 'R' :: '.' :: 'S' :: 'E' :: '1' :: '.' :: _ => 12
  | 'R' :: '.' :: 'S' :: 'E' :: '2' :: '.' :: _ => 13
  | 'R' :: '.' :: 'S' :: 'E' :: '3' :: '.' :: _ => 14
  | 'R' :: '.' :: 'S' :: 'E' :: '4' :: '.' :: _ => 15
  | 'R' :: '.' :: 'S' :: 'E' :: '5' :: '.' :: _ => 16
  | 'R' :: '.' :: 'S' :: 'E' :: '6' :: '.' :: _ => 17
  | 'R' :: '.' :: 'S' :: 'E' :: '7' :: '.' :: _ => 18
  | 'R' :: '.' :: 'S' :: 'E' :: '8' :: '.' :: _ => 19
  | 'R' :: '.' :: 'E' :: 'M' :: 'P' :: '.' :: _ => 20
  | 'R' :: '.' :: 'E' :: 'M' :: 'P' :: 'X' :: '.' :: c :: _ => if c < 'H' then 21 else 22
  | 'R' :: '.' :: 'E' :: 'M' :: 'P' :: 'P' :: '.' :: _ => 23
  | 'R' :: '.' :: 'E' :: 'M' :: 'P' :: 'H' :: '.' :: c :: _ => if c < 'S' then 24 else 25
  | 'R' :: '.' :: 'H' :: 'I' :: 'S' :: '.' :: _ => 26
  | 'R' :: '.' :: 'H' :: 'I' :: 'S' :: 'X' :: '.' :: c :: _ => if c < 'C' then 27 else 28
  | 'R' :: '.' :: 'H' :: 'I' :: 'S' :: 'C' :: '.' :: _ => 29
  | 'R' :: '.' :: 'P' :: 'R' :: 'E' :: 'M' :: 'X' :: '.' :: c :: _ => if c < 'M' then 30 else 31
  | _ => 32

/-- Clamped bucket index in `0..32` guaranteed to lie within `List.range numBuckets`. -/
def bridgeBucketId (rid : String) : Nat := min 32 (bridgeBucketIdRaw rid)

/-- Return the projection bucket for bucket index `0..31`, or `[]` for `>= 32`. -/
def bridgeBucket : Nat → List PrimaryReadingProjection
  | 0 => bucketOT
  | 1 => bucketOTTH
  | 2 => bucketOTWP
  | 3 => bucketGABeforeM
  | 4 => bucketGAFromM
  | 5 => bucketSYN
  | 6 => bucketJA
  | 7 => bucketERBeforeH
  | 8 => bucketERFromH
  | 9 => bucketPAUL
  | 10 => bucketCR
  | 11 => bucketCC
  | 12 => bucketSE1
  | 13 => bucketSE2
  | 14 => bucketSE3
  | 15 => bucketSE4
  | 16 => bucketSE5
  | 17 => bucketSE6
  | 18 => bucketSE7
  | 19 => bucketSE8
  | 20 => bucketEMP
  | 21 => bucketEMPXBeforeH
  | 22 => bucketEMPXFromH
  | 23 => bucketEMPP
  | 24 => bucketEMPHBeforeS
  | 25 => bucketEMPHFromS
  | 26 => bucketHIS
  | 27 => bucketHISXBeforeC
  | 28 => bucketHISXFromC
  | 29 => bucketHISC
  | 30 => bucketPREMXBeforeM
  | 31 => bucketPREMXFromM
  | _ => []

/-- Canonical flat table of all `402` primary-to-premise reading projections
spanning Hinges 1 through 5, Safeguarding, Allocation, Ontology Grounding,
Modal Creation, Personal Identity Continuity, Testimony Dependence, and AI
Standing, including weighted Hinge 3 stream projections, symmetric cultic-exception
MDL rows, four-way Hinge 4 finality mappings, `.constrains` bounds, all eight
canonical Scripture expansion registries (`SE1` through `SE8`), and direct
frontier mechanism couplings (`RecycledMatter`, `TypedMoralRepair`,
`PaperComplianceVacuum`, `DualFear`, and `VanishingRateMiracle`). -/
def primaryToPremiseBridge : List PrimaryReadingProjection :=
  bucketOT ++ bucketOTTH ++ bucketOTWP ++ bucketGABeforeM ++
  bucketGAFromM ++ bucketSYN ++ bucketJA ++ bucketERBeforeH ++
  bucketERFromH ++ bucketPAUL ++ bucketCR ++ bucketCC ++
  bucketSE1 ++ bucketSE2 ++ bucketSE3 ++ bucketSE4 ++
  bucketSE5 ++ bucketSE6 ++ bucketSE7 ++ bucketSE8 ++
  bucketEMP ++ bucketEMPXBeforeH ++ bucketEMPXFromH ++ bucketEMPP ++
  bucketEMPHBeforeS ++ bucketEMPHFromS ++ bucketHIS ++ bucketHISXBeforeC ++
  bucketHISXFromC ++ bucketHISC ++ bucketPREMXBeforeM ++ bucketPREMXFromM

set_option maxRecDepth 8192 in
/-- Kernel-checked exact size of `primaryToPremiseBridge` (`402` rows) so
documentation and registry size stay permanently synchronized. -/
theorem primaryToPremiseBridge_count : primaryToPremiseBridge.length = 402 := rfl

-- Kernel verification that every entry in every bucket `k` hashes back to `k`
-- and that no raw formal premise (`R.PREM.*`) appears as a bridge source.
set_option maxRecDepth 8192 in
private theorem bridgeBuckets_sound :
    ∀ k ∈ List.range numBuckets, ∀ p ∈ bridgeBucket k,
      bridgeBucketId p.sourceReadingId = k ∧ (!p.sourceReadingId.startsWith "R.PREM.") = true := by
  decide +kernel

/-- Every bucket index returned by `bridgeBucketId` lies strictly inside `0..32`. -/
private theorem bridgeBucketId_mem (rid : String) : bridgeBucketId rid ∈ List.range numBuckets :=
  List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left 32 (bridgeBucketIdRaw rid)))

/-- Fast O(1)-dispatched lookup returning every projection row whose
`sourceReadingId` equals `rid`, short-circuiting raw formal premises (`R.PREM.*`)
and scanning only `bridgeBucket (bridgeBucketId rid)`. -/
def projectEntries (rid : String) : List PrimaryReadingProjection :=
  if rid.startsWith "R.PREM." then []
  else (bridgeBucket (bridgeBucketId rid)).filter fun p => p.sourceReadingId == rid

/-- Helper lemma: flattening `f` over a duplicate-free list of keys where `f`
is non-empty at most at one member `k` collapses directly to `f k`. -/
private theorem flatMap_only_at {α : Type*} {ks : List Nat} {k : Nat} {f : Nat → List α}
    (unique : ks.Nodup) (member : k ∈ ks) (empty : ∀ j ∈ ks, j ≠ k → f j = []) :
    ks.flatMap f = f k := by
  induction ks with
  | nil => cases member
  | cons j ks ih =>
    obtain ⟨fresh, uniqueTail⟩ := List.nodup_cons.mp unique
    obtain ⟨atHead, atTail⟩ := List.forall_mem_cons.mp empty
    rcases List.mem_cons.mp member with rfl | inTail
    · have rest : ks.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun i hi =>
        atTail i hi (by rintro rfl; exact fresh hi)
      rw [List.flatMap_cons, rest, List.append_nil]
    · have ne : j ≠ k := by rintro rfl; exact fresh inTail
      rw [List.flatMap_cons, atHead ne, List.nil_append, ih uniqueTail inTail atTail]

set_option maxRecDepth 8192 in
/-- Exact equivalence proof: the O(1) bucketed lookup `projectEntries rid`
always produces the identical result to filtering the full flat table
`primaryToPremiseBridge`. -/
theorem projectEntries_eq_filter (rid : String) :
    projectEntries rid = primaryToPremiseBridge.filter (fun p => p.sourceReadingId == rid) := by
  change projectEntries rid =
    ((List.range numBuckets).flatMap bridgeBucket).filter (fun p => p.sourceReadingId == rid)
  unfold projectEntries
  split
  · rename_i formalId
    symm
    apply List.filter_eq_nil_iff.mpr
    intro p hp heq
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
    simpa only [beq_iff_eq.mp heq, formalId, Bool.not_true, Bool.false_eq_true] using
      (bridgeBuckets_sound k hk p hp).2
  · symm
    rw [List.filter_flatMap]
    refine flatMap_only_at List.nodup_range (bridgeBucketId_mem rid) ?_
    intro k hk different
    apply List.filter_eq_nil_iff.mpr
    intro p hp heq
    have key := (bridgeBuckets_sound k hk p hp).1
    rw [beq_iff_eq.mp heq] at key
    exact different key.symm

/-- Project a single reading ID to all supported executable premise reading IDs. -/
def projectReading (rid : String) : List String :=
  (projectEntries rid).map (·.targetPremiseReadingId)

/-- Neither Romans 5 interpretation selects a finality policy or a rate. -/
theorem romans_five_has_no_dynamics_projection :
    projectReading "R.ER.ROM5.UNIVERSAL_SYMMETRY" = [] ∧
    projectReading "R.ER.ROM5.FAITH_RECEPTION" = [] := by decide +kernel

/-- Expand a list of raw reading IDs (mixing Scripture, Historical, Empirical,
and Formal Premise readings) by appending every premise reading projected via
`primaryToPremiseBridge`, preserving order and removing duplicates. -/
def expandPrimaryReadings (rids : List String) : List String :=
  let projected := rids.flatMap projectReading
  (rids ++ projected).foldl (init := []) fun acc x =>
    if acc.contains x then acc else acc ++ [x]

end DDF.Kernel.ReadingBridge
