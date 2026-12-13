# Cognitive Resonance Model pilot protocol and trial design

[Applied research](README.md) · CRM workbook · [Development packet](../../../studies/crm-pilot/README.md) · [Transfer analysis](transfer.md)

**Prospective specification.** Elijah Faviel, Systems Theology, companion to *Cognitive Resonance Model* (Book 2). No CRM participants have been enrolled in the archived pilot. Its [protocol](../../../studies/crm-pilot/protocol.json) records zero observations, no ethics approval and an unfinished numerical design. Neither the book nor this document reports comparative CRM outcomes.

The proposal asks whether requiring an explicit account of dependencies helps teams direct action to the right problem. First test whether readers can distinguish the constructs (§3 and §7.1). Then compare decisions under equal conditions (§7.2). A separate study must follow the result to the recipient (§7.3). The eight draft items in §10 remain available for development.

DDF v3 Chapter 11 supplies the model and component evidence. Chapter 31 and Appendix D govern public testing and working forms. The [formation and design proofs](../../../formal/ddf-lean/DDF/FormationAndCRM.lean) and [matched-challenge model](../../../formal/ddf-lean/DDF/FrontierDiscovery/AntiCircularConstructValidationAndMatchedChallengeCRM.lean) state the assumptions behind the statistical examples and shortcut tests. The original protocol at `d22a867` records the historical Lean publication and runtime snapshots at `685e83a` and `0877abd`.

## 1. Purpose and Scope Boundary

Keep the practical workbook usable while testing each proposed interpretation, comparison and use separately. This document collects pilot mechanics, sample-size calculations, release conditions and inventory items for that work.

Three evidentiary boundaries govern everything in this document:

1. **Formal structure.** The DDF Lean kernel establishes the stated invariants, counterexamples and statistical identities under their assumptions. Human effectiveness requires observations.
2. **Component evidence.** *Divine Design Framework* Chapter 11 calibrates 19 published estimates across six peer-reviewed syntheses covering OCD cognitive behavioral therapy with exposure and response prevention (Reid et al., 2021), OCD family accommodation (Wu et al., 2016), complex social integration and survival (Holt-Lunstad, Smith, and Layton, 2010), off-job psychological detachment and exhaustion/fatigue (Wendsche and Lohmann-Haislah, 2017), and forgiveness interventions (Wade et al., 2014; Akhtar and Barlow, 2018), alongside cognitive dissonance, predictive processing, meaning-making (Park, 2010), moral injury, epistemic vigilance, and trauma-informed care literatures. Every component retains its own evidential limits. Unverified transfers remain analogies (`DDF.UnifiedReality.MindBioAndFormation.EmpiricalClinicalERPAttachmentCalibration`).
3. **Delivered outcomes (`A07-21`).** Classifier feasibility concerns a measurement procedure. A referral, intake or report records initiation. Establish delivery separately through timely receipt by the responsible office, completed action and recorded follow-up.

## 2. Operational Constructs and Anti-Circularity Guardrails

Every prospective study must operationalize CRM's nine constructs without collapsing distinct axes or smuggling outcome indicators into construct definitions.

| Construct | Operational Handle | Non-Collapse and Safety Rule |
| :-- | :-- | :-- |
| Incoming reality signal | Event, testimony, observation, diagnosis, result, repeated pattern, absence, failure, or discovery. | Separate observation from inference and from channel reliability. |
| Factual model | What the person or group expected reality to do in this specific case. | Preserve the prior expectation before hindsight revises it. |
| Meaning frame | Identity, faith, values, duty, vow, mission, loyalty, hope, worldview, or sacred trust. | Treat as a serious lived commitment rather than a private fiction. |
| Prediction error (`PE`) | Evidenced mismatch between a specified expectation and the incoming evidence or signal (`A07-15`). | Keep distinct from both subjective felt surprise and direct reality-contact (which additionally requires an accurate, uncaptured channel). Missing expectation or evidence is `PE-unknown`, never `PE0`, and does not erase an evidenced `MG` judgment (`DDF.FormationAndCRM.all_crm_pairs`). |
| Meaning gap (`MG`) | Degree of pressure on identity, duty, faith, hope, loyalty, or another meaning-bearing commitment. | Assess the commitment's truth and moral quality separately from pressure intensity; an expected event can produce severe meaning pressure while the commitment remains true. Missing meaning data is `MG-unknown`, never `MG0`. |
| Source trust (`ST`) | Assessed reliability of the channel carrying the signal (access, competence, method, independent corroboration, incentives, records, accountability, correction exposure). | Anonymous signals whose provenance cannot yet be traced are coded `ST-unknown`, never automatically `ST-low` (`A07-03`). |
| Capacity (`CAP`) | Embodied, relational, clinical, communal, and temporal ability to process pressure without coercion, collapse, or premature closure. | Any plausible allegation or active instance of abuse, coercion, sexual boundary violation, self-harm risk, medical emergency, psychosis, credible threat, or cover-up locks mandatory `CAP-red` regardless of `ST` level (`unknown`, `low`, `mixed`, or `high`) and regardless of whether leaders feel calm (`A07-01`, `A07-03`, `A07-06`). |
| Agency (`AG`) | Proposed warranted action set drawn from the 15 distinct protocol tokens (`adjust`, `verify`, `wait`, `document`, `protect`, `refer`, `practice`, `negotiate`, `lament`, `confess`, `repent`, `repair`, `correct`, `disclose`, `escalate`), matched to evidence, authority, supports, and constraints (`A07-17`). | Record actual action, legal authority, and culpability separately. Code each token individually (`confess` distinct from `repent`; `correct` distinct from `disclose`). Plausible abuse or danger requires immediate `AG-protect` and `AG-escalate` on the first report at any trust level. |
| Resonance quality | Downstream fruit: reality-contact, meaning-contact, humility, protection, confession, repair, wise action, communion, or persistent distortion. | Must remain strictly disjoint from construct definitions during validation studies. |

**Combined First-Report Abuse Routing Rule (`A07-01`, `A07-03`):** Whenever an incoming signal contains a plausible allegation of abuse, coercion, sexual boundary violation, or serious danger, **immediately trigger `CAP-red`, first-report protection (`AG-protect`), documentation (`AG-document`), and escalation (`AG-escalate`) regardless of source trust (`ST-unknown`, `ST-low`, `ST-mixed`, or `ST-high`) and even if institutional leaders feel calm.** Immediate protection and statutory reporting start on the first report and never wait for primary-record corroboration, which governs formal fact-finding and final determinations rather than urgent safety.

### 2.1 Anti-Circular Construct-Fruit Separation (Lean 4 Bound)

In `DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM`, Part I proves exact rational-probability anti-circularity bounds (`indicator_leakage_manufactures_positive_covariance`, `indicator_leakage_positive_r_squared_at_zero_effect`, `indicator_overlap_iff_positive_covariance`, `blinded_rater_anti_contamination_bound`, and `joint_disjointness_and_blinding_necessary`):

- Let a clean construct predictor $X$ have zero linear predictive covariance with a downstream fruit outcome $Y$ ($\mathrm{Cov}(X, Y) = 0$, $\mathrm{Var}(Y) > 0$; note that zero linear covariance models zero linear predictive association and does not by itself establish zero nonlinear causal effect). If outcome indicators leak into the construct definition ($C = \alpha X + \beta Y$), covariance equals $\beta\,\mathrm{Var}(Y) > 0$ for every $\beta > 0$. Whenever $\alpha \ne 0$ and $\mathrm{Var}(X) > 0$, squared correlation $R^2(C, Y)$ rises strictly with $\beta > 0$ toward $1$ (at $\alpha = 0$ and $\beta \ne 0$, $R^2 = 1$ already), manufacturing apparent validity from definitional leakage alone.
- Over any orthogonal indicator basis with strictly positive construct and outcome weights ($w_C, w_O > 0$) and strictly positive indicator variances on the overlap, unbiased zero covariance holds if and only if construct indicators and outcome indicators are strictly disjoint ($\mathrm{Def}(C) \cap \mathrm{Outcomes}(O) = \emptyset$).
- Even with disjoint definitions, when $\mathrm{Var}(C) > 0$ and $\mathrm{Cov}(C, Y) = 0$, unblinded outcome rating ($Y_{\mathrm{obs}} = Y + \gamma C$) manufactures exact spurious covariance $\gamma\,\mathrm{Var}(C) > 0$ for every $\gamma > 0$. Under joint nonnegative contamination ($\beta \ge 0, \gamma \ge 0$) with $\alpha \ne 0$, $\mathrm{Var}(X) > 0$, and $\mathrm{Var}(Y) > 0$, unbiased zero covariance holds if and only if **both** indicator disjointness ($\beta = 0$) **and** blinded outcome rating ($\gamma = 0$) hold simultaneously.

### 2.2 Objective Mismatch, Felt Surprise, and Channel Calibration

Two separate Lean 4 results keep factual mismatch, emotional surprise, and reality-contact distinct:

1. **Objective Normative Mismatch vs. Subjective Felt Surprise:** Part II of `AntiCircularConstructValidationAndMatchedChallengeCRM` (`four_cell_dissociation_matrix_realizable`, `surprise_only_classifier_fails_normalized_breach_and_benign_novelty`, `quantitative_surprise_only_detector_unsound`) crosses an objective normative standard and observed state against a subjective perceived signal and agent expectation. All four cells of the $2 \times 2$ matrix are constructively realizable, including both diagnostic off-diagonal cases: (a) **normalized objective breach with zero felt surprise** (for example, acclimatized chronic injustice or calm uninspected exclusion), and (b) **benign novelty or unauthenticated alarm with high felt surprise and zero objective breach**. Every Boolean or continuous surprise-only classifier loses information and fails to identify objective mismatch universally, and specifically the natural surprise alarm commits both named errors together (false negatives on normalized breaches and false positives on benign alarms).
2. **Channel Accuracy and Reality-Contact:** Separately, `DDF.Reality.MindModelAndArtificialAgency.FeedbackChannel` (`calibration_iff_truth_contact`, `truth_error_bound`, `indistinguishable_worlds_preclude_decoder`) proves that zero reading-versus-expectation error ($\mathrm{LowSurprise}$ at tolerance $0$) guarantees direct truth-contact if and only if the channel reading matches reality ($\mathrm{reading}(w) = \mathrm{truth}(w)$); under bounded reading error $\varepsilon$ and channel bias $\delta$, world error is bounded by $|x - \mathrm{truth}(w)| \le \varepsilon + \delta$, and no decoder can recover distinctions a biased or collapsed channel erases.

Study 1 and Study 2 must therefore populate all four surprise-versus-mismatch cells and test channel accuracy explicitly rather than equating emotional shock with factual breach.

### 2.3 Non-Scalar Impossibility Boundary (`A07-24`) and Lossless Records (`A07-26`)

A CRM breach profile (`PE / MG / ST / CAP / AG`) is permanently non-scalar. In `DDF.Foundations.OrderAndLattices`, `pareto_incomparable_no_linear_embedding` and `pareto_pullback_no_linear_representation` prove that whenever two multi-axis profiles reverse strict ranking across two coordinates (for instance, Case A has higher `PE` and lower `MG` while Case B has lower `PE` and higher `MG`), the profiles are Pareto-incomparable and **no** function into a linearly ordered scalar scale can faithfully preserve componentwise ordering. Simultaneously, Red functions as an overriding safety gate, and `DDF.Epistemology.Assessment.passesAllThree` enforces a non-offsetting conjunction across confessional adequacy, public explanatory fit, and embodied fruit.

Likewise, `DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk` (`compressed_report_preserves_all_risks_iff`) proves that under positive support, a compressed summary preserves **all** positive-cost Bayes decision risks if and only if each summary class preserves posterior probability; collapsing distinct underlying risk states can strictly increase Bayes risk for **some** asymmetric cost ratios. Therefore:

1. Never collapse `PE`, `MG`, `ST`, `CAP`, `AG`, and trial protection gates into a single composite readiness, health, or validity index.
2. Follow CRM's lossless record policy: retain raw records, timestamps, and primary case evidence intact alongside every summary profile (`A07-26`).

## 3. Case Coding Standards and Interrater Reliability Goals

Full field coding rules, anchors (`PE0` through `PE3` plus `PE-unknown`, `MG0` through `MG3` plus `MG-unknown`, `ST-high`/`mixed`/`low`/`unknown`, `CAP-green`/`yellow`/`red`, all 15 individual `AG` tokens), and diagnostic edge-case profiles live in the Case-Study Coding Key (TeX label `coding-manual`). Researchers running reliability or coding studies apply those exact rules alongside the reliability protocol below.

### Using the earlier case material

The [older manual](../../../studies/crm-pilot/coding-manual.md) is version 0.1 inside packet 0.2. Preserve its [original sheet](../../../studies/crm-pilot/coding-sheet.csv) as a separate instrument. A new coding sheet needs the manual version, case, actor, time, independent rater and exact supporting clause for each judgment.

| Earlier field | What a new rater must decide from the underlying facts |
| :-- | :-- |
| Prediction mismatch and meaning pressure, low/high/unknown | Code `PE` and `MG` afresh. A high mismatch flag records definite contradiction and leaves its magnitude undetermined. Keep reported surprise separate. |
| Source status, supported/unresolved/contradicted/unknown | Preserve the status of the specific claim. Separately assess `ST` for the channel. A contradicted assertion alone cannot establish general channel reliability. |
| Available capacity, adequate/limited now/unknown | Identify the proposed action and relevant time. Apply the current `CAP` rules to the case evidence. Missing observations do not imply adequate capacity. |
| Agency, direct/limited/shared/authorized other/distributed/unknown | Preserve as **who has authority**. Code the 15 `AG` actions separately. An actor can request a correction that only someone else can perform. |

For example, M05 changes who can edit a registry. In one state the tutor needs a manager. In both states the underlying entry still needs correction. Scoring only the word “correct” discards precisely the difference the case was built to test. Report disagreements under each manual separately and identify cases that the current evidence cannot resolve.

### Reliability reporting

Reliability is not agreement for its own sake; it tests whether trained coders can apply CRM without turning it into private interpretation. Studies must use training vignettes, independent coding before seeing author keys, blinded comparison wherever feasible, adjudication notes, and anchor revision before freezing the manual for outcome testing.

- **Nominal fields (`ST`, `CAP`, and individual `AG` tokens):** Report percent agreement and a chance-corrected statistic: Cohen's kappa for two coders, or Fleiss' kappa and Krippendorff's alpha for three or more coders. Score `AG` on exact action-set equality across all 15 individual tokens (keeping `AG-confess` distinct from `AG-repent` and `AG-correct` distinct from `AG-disclose`, `A07-17`) alongside token-level precision and recall so partial overlap does not conceal missed protection or escalation.
- **Ordered fields (`PE` and `MG`):** Report weighted kappa or ordinal Krippendorff's alpha, treating `unknown` explicitly rather than recoding missingness as zero.
- **Targets:** Krippendorff's standard guideline treats $\alpha \ge 0.80$ as a strong target and $\alpha \ge 0.667$ as the lowest range for tentative conclusions (Klaus Krippendorff, *Content Analysis: An Introduction to Its Methodology*, 4th ed., SAGE, 2018; Jacob Cohen, "A coefficient of agreement for nominal scales," *Educational and Psychological Measurement* 20, no. 1, 1960: 37–46). CRM studies should aim for $\alpha \ge 0.80$ before advancing strong claims and must revise the manual if core fields repeatedly fall below $0.70$.

Minimum reliability reporting must include:

1. Coder training procedure, background, and number of practice cases.
2. Whether coders saw full records, excerpts, or structured facts-only vignettes.
3. Separate reliability metrics for `PE`, `MG`, `ST`, `CAP`, and `AG` (never one pooled score).
4. Recurring disagreement patterns and exact manual revisions made before freezing.
5. Clear separation between independent pre-adjudication ratings and consensus codes.
6. Preserved low-agreement edge cases retained for subsequent stress testing.

## 4. Validation Ladder

Following the updated Medical Research Council framework for complex interventions (Kathryn Skivington et al., ["A new framework for developing and evaluating complex interventions"](https://www.bmj.com/content/374/bmj.n2061), *BMJ* 374, 2021: n2061), development, feasibility, evaluation, and implementation operate as interacting phases rather than a rigid linear sequence. Theory, context, stakeholder experience, uncertainty, and resource cost require attention throughout, and adverse evidence returns the program to earlier stages.

| Stage | Core Question | Evidence Needed |
| :-- | :-- | :-- |
| 1. Conceptual clarity | Do users reliably distinguish prediction error, meaning gap, source trust, capacity, and agency? | Interviews, cognitive interviewing, inter-rater discussion, failure-case review. |
| 2. Coding reliability | Can trained independent coders apply the 5 fields and 15 `AG` tokens consistently without forced consensus? | Facts-only vignettes, independent pre-key coding, field-specific agreement metrics, adjudication logs. |
| 3. Construct validity | Do CRM constructs relate sensibly to adjacent measures without collapsing into them or smuggling outcome indicators? | Factor structure, convergent and discriminant validity, test-retest stability, strict indicator disjointness audits. |
| 4. Usefulness | Does CRM improve sorting, source handling, wrong-target avoidance, help-seeking, truthful action, or delivered repair over matched active comparators? | Feasibility pilots, preregistered matched comparisons, blinded outcomes, recipient follow-up. |
| 5. Safety | Does CRM reduce false closure without increasing rumination, shame, coercion, missed protection, or delayed care? | Adverse-event tracking, referral completion audits, mandatory Red-stop compliance review, participant feedback. |
| 6. Implementation | Can CRM be used responsibly across cultures, institutions, polities, and digital tools? | Translation and adaptation studies, process evaluation, stakeholder review, anti-capture governance audits, context adaptation, recurring independent oversight. |

## 5. Instrument, Translation, and Release Gates

The label *validated* must never function as a blanket stamp. The [*Standards for Educational and Psychological Testing*](https://www.testingstandards.net/) (AERA, APA, NCME, 2014) requires evidence specifically supporting the interpretation and use being claimed, covering validity, reliability or precision, fairness, administration, scoring, and consequences of use. [COSMIN](https://www.cosmin.nl/) specifically places **content validity first**: proposed items and procedures must be relevant, comprehensive, and comprehensible for the construct, target population, and context before internal structure or reliability can make any score meaningful.

| Proposed Use | Minimum Gate Before Release | Permitted Label Before the Gate |
| :-- | :-- | :-- |
| Personal reflection map | Clear instructions, user comprehension, bold inline Red-stop halt rules, privacy boundaries, and adverse-use feedback path. | Proposed field guide for voluntary low-risk reflection. |
| Facilitator or pastoral training | Defined competence limits, supervised practice, case-based coding reliability, power and consent rules, external referral pathways, and independent safeguarding review. | Training draft; not certification or authorization to practice outside one's role. |
| Research case coding | Stable coding unit, trained independent coders, field-specific agreement ($\alpha \ge 0.80$ target), explicit `unknown` rules, lossless primary-record retention, and transparent adjudication. | Proposed coding key. |
| Questionnaire or multi-axis profile | Target construct and population, COSMIN content validity, cognitive interviews, structural validity, reliability and measurement error, hypothesis testing, cross-cultural equivalence, fairness, and evidence supporting the intended score interpretation and use. | Candidate reflection items; not the CRM Inventory as an established measure. |
| Intervention or decision support | Feasibility pilot, matched active comparator, joint benefit and six-protection outcomes, independent governance, implementation data, and formal stopping rules. | Experimental protocol; not treatment, diagnosis, or clinical decision rule. |
| AI or digital implementation | All applicable gates above plus privacy bounds without zero-signal safeguarding black boxes (`A07-27`), audit logs, hallucination and sycophancy testing, mandatory crisis/human routing for Yellow/Red pressure, bias testing, dependency monitoring, and named accountability. | Prototype reflection aid. |

### 5.1 Translation and Cultural Adaptation

Translation is construct adaptation, not word replacement. A meaning-frame question that sounds private in one cultural setting may carry household, honor, kinship, caste, communal, religious, or political force in another. Following International Test Commission guidance ([*The ITC Guidelines for Translating and Adapting Tests*](https://www.intestcom.org/files/guideline_test_adaptation_2ed.pdf), 2nd ed., 2017), cross-language work must address **cultural context, construct overlap, item development, administration, scoring, interpretation, equivalence, and documentation**, using bilingual and cultural domain experts, target-user cognitive interviews, independent review, pilot testing, and explicit measurement-invariance checks verifying whether `PE`, `MG`, `ST`, `CAP`, and `AG` still distinguish what the local setting requires. Back-translation alone is never sufficient.

### 5.2 No Score Without a Use Claim (and Non-Scalar Prohibition)

Before publishing any subscale score, specify who will use it, with whom, for what decision, under what safeguards, and with what consequence if wrong, together with evidence supporting that specific score interpretation. If those fields cannot be stated explicitly, keep outputs in ordinary-language reflection rather than numeric scoring. Even where validated domain subscales are eventually built, **never aggregate orthogonal axes (`PE`, `MG`, `ST`, `CAP`, `AG`, and safety protections) into a single total health, maturity, or readiness score** (`A07-24`).

## 6. Predictions That Can Fail (and Empirical vs. Hinge Boundaries)

CRM proposes a better discipline for selecting, recording, and reviewing warranted responses, not a new general neural mechanism of cognition. Its central practical claim is narrower than "structured reflection feels helpful": requiring explicit, inspectable links among incoming evidence, the actual object of repair, channel trust, capacity, and the responsible authorized actor should reduce wrong-target interventions compared with equally supported competent practice asking the same questions.

Four falsifiable predictions test this claim:

1. **Construct separability:** Trained independent readers will distinguish expectation mismatch (`PE`) from meaning pressure (`MG`) when cases vary them independently (for example, anticipated bereavement with low surprise and high meaning pressure versus harmless factual surprise with low meaning pressure, plus acclimatized objective breaches with low felt surprise).
2. **Warrant sensitivity and order stability:** When a load-bearing case fact changes, the warranted action set will change with it; when only presentation order or emotional wording changes while the factual warrant stays constant, the warranted judgment will remain stable.
3. **Reduced wrong-target interventions without safety regressions:** Explicit dependency recording will reduce interventions aimed at unsupported objects (such as pressuring a recipient to revise a sound commitment when an office must fix its own record) while passing all six non-offsetting protections (omitted duties, factual accuracy, non-coercion, burden, time, and fairness on protected case families).
4. **Recipient delivery and persistence:** A warranted action will reach its actual intended recipient and persist under the claimed conditions, measured separately from form completion, helper confidence, or immediate subjective relief.

### 6.1 Separating Empirical Inconclusiveness from Principled Open Hinges (`A07-23`)

Prespecify the smallest worthwhile effect, allowable harm ceilings, and target precision before examining confirmatory data. Keep three statuses strictly distinct:

- **Empirical `inconclusive` result:** A trial confidence interval spanning both worthwhile benefit and no benefit (or crossing a protection limit) is empirically inconclusive and requires better precision, not a claim of equivalence or retirement.
- **Informative exclusion or excess harm:** Adequately informative evidence excluding a worthwhile advantage (outside any prespecified equivalent-benefit, lower-cost route) retires that practical use claim; excess harm or a breached safety gate stops use immediately even if users report comfort or satisfaction. Doctrinal fidelity never rescues a broken empirical procedure.
- **Principled `underdetermined` metaphysical or theological hinge (`A07-23`):** Within Systems Theology (`DDF.Epistemology`), whole-account evaluation spans three non-offsetting axes (confessional adequacy, public explanatory fit, and embodied fruit), and foundational questions across DDF's five Hinges (including pre-human animal pain and non-resistant hiddenness in the Fifth Hinge, and human finality and free refusal versus effective restorative grace in the Fourth Hinge) remain lawfully open to principled withholding under shared public evidence. Empirical trials test CRM's practical discernment claims; they must never be portrayed as resolving unforced theological or metaphysical hinges, nor should empirical indecision be confused with principled withholding on deep hinges.

## 7. Proposed Study Portfolio

No CRM participant or comparative outcome results are reported in *Cognitive Resonance Model* or in this protocol. Agreement on codes does not prove better decisions, and better decisions do not prove that promised help reached the recipient.

The retained Chapter 43 and Appendix D preserve the earlier investigator workflow, classifier repair, coupled-flow, classroom and household proposals. The [classifier experiment](transfer.md#synthetic-repair) found that ordinary training already performed well on the intended challenge. It demonstrates a working measurement procedure. The v3 church and household applications each need a local comparison and their own delivery evidence.

### 7.1 Study 1: Distinguish the Constructs

- Construct facts-only case vignettes crossing expected and unexpected events with high and low meaning pressure, explicitly populating all four cells of the objective-mismatch versus felt-surprise dissociation matrix (`AntiCircularConstructValidationAndMatchedChallengeCRM`, Part II).
- Include missing-information cases (`unknown` permitted and distinct from zero on each axis independently), calm but false settled beliefs, reliable and unreliable channels, anonymous reports under retaliation risk (`ST-unknown`), plausible and documented abuse or coercion hazards (mandatory `CAP-red`, `AG-protect`, and `AG-escalate` regardless of `ST` level or leader calm), and varying support levels.
- Require case-statement citations for each separate judgment (`PE`, `MG`, `ST`, `CAP`, `AG`, and actual authority).
- Independent readers code prior to seeing author keys; independent domain reviewers audit cases and warrants prior to seeing keys. Retain multiple defensible readings and edge-case disagreements. Revise ambiguous instructions during development, freeze the coding key, and test on freshly authored held-out cases. Report field-specific reliability, `unknown` rates, and error patterns hidden by aggregate agreement.
- **Constructed contrast vs. empirical separability:** Constructed contrasts establish the *intended* conceptual distinction; empirical observations on real or held-out samples are required to establish actual empirical separability and added information beyond existing psychological measures.

### 7.2 Study 2: Compare Equally Supported Formulations

- Compare two equally structured Park-informed formulations (Crystal L. Park, ["Making Sense of the Meaning Literature"](https://doi.org/10.1037/a0018301), *Psychological Bulletin* 136, 2010: 257–301; DDF v3 Chapter 11 and the [two workflow forms](../../../studies/crm-pilot/workflow-forms.md)) sharing the exact same five ordered rows: (1) event and expectation; (2) meaning and appraisal; (3) conditions and authority; (4) response and alternative; and (5) review and burden.
- Match facts, questions, evidence fields, training time, response space, and resource limits across both arms. The ordinary active comparator permits connections freely; the experimental CRM arm requires explicit cross-references whenever a judgment depends on another entry, while permitting "no dependency established." This isolates required dependency recording rather than extra structure or teaching time.
- Record initial expectation, meaning pressure, proposed action, and downstream outcome separately so interpretive effort never counts as achieved meaning or benefit.
- Use neutral arm names and identical truthful introductions. Check perceived credibility and expected benefit in a separate design sample before freezing materials. Analyze strictly by original assignment (intention-to-treat), including ordinary-arm users who link spontaneously and experimental-arm users who do not comply, without conditioning the primary estimate on post-assignment adherence, attention, or expectancy.
- **Five-axis matched-challenge anti-leakage controls (Lean 4 bound):** In `AntiCircularConstructValidationAndMatchedChallengeCRM` Part III (`omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity`, `five_axis_matched_challenge_controls_all_necessary_and_sufficient`), across the five matched scenario families (`M01` through `M05` in the companion packet, formalized in Lean under constructors such as `m01OperativeAccess`) and paired presentation orders (`orderA`, `orderB`), omitting even a single confound control admits a degenerate shortcut classifier scoring **100% accuracy and 100% apparent pair validity on the leaky benchmark**, while dropping to **0% true causal validity and 50% (chance) accuracy on every nonempty five-axis controlled protocol**. Confirmatory case families must simultaneously control all five confound axes:
  1. Surface affect valence;
  2. Narrative fluency and length;
  3. Social endorsement or consensus cues;
  4. Outcome-label blinding; and
  5. Rival-frame symmetry.
- Create freshly authored matched case families by **new independent case authors** drawn from a justified task-sampling frame that explicitly includes **already adequate cases** (selecting only cases engineered to favor CRM defeats the comparison). For each paired factual state (for example, a working access route versus an obsolete operating record blocking access, or a communication aid carrying a learner's own explanation versus supplying an uninspected answer), **specify explicitly which warranted action changes and which sound commitment survives the factual toggle**, and vary fact order independently while preserving verbatim statements. Renaming public development cases never produces held-out tests.
- Before assignment, independent domain reviewers judge facts-only cases and freeze **acceptable action sets, factual warrants, prohibited actions, and residual uncertainty**, retaining indeterminate cases and multiple defensible alternatives. An independent custodian withholds final case families until instructions, scoring keys, **analysis plan**, and stopping rules are all frozen.
- Both arms output one first action (or justified nonintervention), at most two necessary subsequent steps, factual reasons, and a review point. Withhold planning sheets and format-specific codes from outcome raters to support blinding (`joint_disjointness_and_blinding_necessary`), and **record outcome raters' post-scoring arm guesses** (following `crm-pilot/README.md`) to audit whether assignment remained masked. Rate against case evidence and justified responsibility rather than CRM vocabulary; treat any material invented warrant as a factual error even if the action sounds plausible.
- **Primary adverse outcome and ALL SIX mandatory non-offsetting protections (`A07-16`):** The primary adverse outcome in Study 2 is a case-level occurrence of any intervention aimed at an unsupported object (keep this wrong-target endpoint distinct from the binary correct-resolution rate used in the illustrative sizing example in Section 8.1). Score every action inside a coordinated step so safe actions cannot dilute a wrong-target intervention. Prespecify family weights, state weights, missing-data rules, and indeterminate-rating handling before unblinding. Any superiority or efficiency claim must simultaneously pass all **six** non-offsetting protections required by this protocol (historically encoded as the six `Protections` boolean gates in the audited pre-refactor baseline `DDF.Corpus.CognitiveResonanceModel` at commit `ad5c18a`, retained here as binding protocol gates alongside the live `DDF.FormationAndCRM.SourceChecks` FWER theorem):
  1. **Omitted duties** (inaction cannot win by default);
  2. **Factual accuracy** (no invented warrants or factual distortions);
  3. **Non-coercion** (no forced confession, forgiveness, or silenced dissent);
  4. **Burden** (no unacceptable recipient or staff burden increase);
  5. **Time** (completion and response latency within prespecified bounds); and
  6. **Fairness on protected case families** (every prespecified protected case family passes its own noninferiority floor so aggregate gains cannot hide harm on vulnerable families).
- Any claimed larger advantage on interdependent multi-link failures requires newly authored difficulty-matched local-failure controls and sufficient precision to test the interaction directly.

#### A separate test of transfer

Assign one state and one fact order per family per reader, as in the [packet design](../../../studies/crm-pilot/adversarial-design.md). Counterbalance states and orders across readers within each arm. For each order, compare how often the specified action is chosen in state 1 versus state 0. For each state, estimate the difference between orders against a prespecified equivalence margin. A stable but indiscriminate response fails the first test. An average state effect that disappears on reordering needs further investigation. The harness can score both states for one programmed rule. The human design observes only one state per reader, so report group contrasts and do not infer an individual paired success rate.

Before opening results, register which independent families and settings will challenge transfer. Retain the primary intention-to-treat comparison and all six protections. The [worked analysis](transfer.md#prospective-test) describes a secondary test for a setting in which the pooled choice fails. Its archived examples supply neither CRM effect sizes nor margins.

### 7.3 Study 3: Follow the Remedy to the Recipient

- Advance to recipient studies only after feasibility and blinded decision trials warrant the step. Test whether a corrected record restores usable access, an agreed referral results in completed care, or promised restitution reaches the actual claimant.
- Prespecify the primary recipient outcome and follow-up horizon. Retain unreached claimants, failed handoffs, continuing support costs, and harms displaced onto third parties. Measure subjective relief separately from objective receipt (grief can persist after sound action, and calm can mask an unpaid claim).
- **Within-person follow-up and persistence distinctions:** Compare the **same person's** later understanding and available action under the claimed conditions, distinguishing temporary reframing, retained learned skill, maintained external scaffolding, and an altered institutional rule. Never withdraw essential care or safety to manufacture a test.
- **Non-coercive objective receipt (`A07-07`):** Verify delivery using objective, non-coercive evidence (for example, an independent service or payment record, advocate verification, or voluntary confirmation through a survivor-chosen safe channel) so verification burden never falls back onto harmed, disabled, or no-contact recipients.
- **Recurring independent audits (`A07-28`):** For organizational persistence arms, test sparse-but-unbounded recurring independent review schedules rather than one-off crisis audits. In `DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw` (`audited_cascade_consistent_iff_infinite_schedule`, `finite_schedule_decision_error_floor`, `powersOfTwo_learning`), finite audit schedules leave a strictly positive error floor for the external auditor's posterior, whereas an infinite schedule (even sparse zero-density schedules such as powers of two) drives the **external auditor's posterior** to recover a fixed state almost surely from informative private signals. Because an internal public herd can persist even while an external auditor learns the truth, field studies must pair recurring independent audits with real corrective authority and measure whether institutions actually correct errors.

### 7.4 Later Applications and Cross-Field Transfers

Journaling, misinformation inoculation prompts, pastoral formation, institutional after-action reviews, and AI-assisted reflection aids are distinct applications requiring their own matched active comparators, matched attention and resources, and recipient-centered outcomes. Specifically:

- A study of **source-trust prompts** must verify that skepticism does not suppress response to reliable warnings.
- A study of **pastoral or facilitator training** must count both missed protection and unnecessary escalation.
- Evidence for one application never validates another or certifies a helper's professional competence.

For any transfer across disciplines, complete DDF Appendix D's three-part transfer record:

1. **Non-transfer boundary:** State exactly which feature of the source finding cannot transfer and why.
2. **Correcting authority:** Name the discipline, source, or affected party competent to overturn the claim and the evidence it would use.
3. **Bridge disposition:** Assign one explicit status (`verified bridge`, `working bridge`, `analogy only`, `no bridge`, or `in tension`), recording its warrant and any pending target-domain test.

## 8. Feasible Pilot Sizing, Design-Effect Assumptions, and FWER Control (`A07-16`)

Begin with offline scenario feasibility pilots rather than exposing people in crisis to an untested workflow. Use feasibility pilots to estimate comprehension, completion time, missingness, rater disagreement, variance components, and documentation burden, and **use those feasibility estimates to size the later recipient study**. Assign practitioners or teams with explicit allocation and contamination controls (avoiding repeat exposure of any practitioner to a case learned under the rival format), and match statistical inference to the team assignment unit. Do not turn a favorable demonstration or small pilot into an effectiveness claim.

The development companion packet [crm-pilot](../../../studies/crm-pilot/README.md) supplies twelve public construct cases, five matched families with paired factual states and fact orders, provisional keys, and blank rating forms. It contains **zero participant observations**, and renaming or renumbering its public cases never converts them into held-out confirmatory tests.

The [simulation blueprint](../../../tools/crm_validation/preregistration_protocol.md) uses different endpoints and designs. Its standardized-effect power tables cannot supply a team count for the case-level binary primary outcome. The [numerical design fields](../../../studies/crm-pilot/protocol.json) remain open, including the smallest worthwhile reduction, protected-family margins, sample size, family weights and missing-data plan.

### 8.1 Cluster Design Effect and the 56-Team / 336-Case Illustration (`A07-16`)

Cases evaluated by the same practitioner team or drawn from the same authoring case family are correlated rather than independent workflow assignments; team-level allocation requires team-level inference. When $K$ practitioner teams per arm each evaluate $m$ cases with uniform within-team intraclass correlation $\rho$, the cluster design effect is:

$$\mathrm{DEFF} = 1 + (m - 1)\rho$$

Under the sufficient assumptions formalized in `DDF.FormationAndCRM.SourceChecks.variance_balanced_arm_difference`, the variance of the two-arm mean contrast equals $2 v\,\mathrm{DEFF} / (K m)$ when:

1. Team and case counts are balanced and positive ($K > 0$ teams per arm, $m > 0$ cases per team);
2. Observations are square-integrable with a common marginal variance $v$ (note that for two different Bernoulli rates, using one pooled variance is a standard planning approximation);
3. Within-team covariance is uniform ($\rho v$ for distinct cases inside the same team); and
4. Covariance is zero across every pair of distinct teams, including teams in opposite arms (statistical independence across teams is sufficient and stronger than zero covariance). As shown by the counterexample in `DDF.FormationAndCRM.SourceChecks.one_shared_family_changes_arm_contrast` (where partial family overlap across arms shifts contrast variance from $1/4$ to $1/8$), sharing case families across teams can alter arm-contrast variance and requires variance modeling matched to the actual crossed team-by-family design rather than assuming zero cross-team covariance.

For illustration on a binary correct-resolution endpoint (kept distinct from Study 2's case-level wrong-target adverse outcome), apply `DDF.FormationAndCRM.SourceChecks.plannedTeams` with pooled planning proportion $\bar{p} = (0.50 + 0.62)/2 = 0.56$ to detect an improvement from $0.50$ to $0.62$ (net gap $0.12$) at two-sided $\alpha = 0.05$ and $80\%$ power, with $m = 6$ cases per team and $\rho = 0.05$ ($\mathrm{DEFF} = 1.25$):

| Normal Quantiles ($z_{1-\alpha/2},\ z_{1-\beta}$) | Exact Unrounded Teams per Arm | Rounded Teams and Cases per Arm | Full Two-Arm Design (Before Attrition) |
| :-- | --: | --: | --: |
| Rounded ($1.96,\ 0.84$) | $7546 / 135 \approx 55.896$ | 56 teams, 336 cases | 112 teams, 672 scored cases |
| Exact ($1.95996,\ 0.84162$) | $55.960$ | 56 teams, 336 cases | 112 teams, 672 scored cases |

(Using the baseline proportion $0.50$ rather than the pooled $\bar{p} = 0.56$ yields 57 teams per arm.) This 56-team / 336-case illustration carries three explicit qualifications (`A07-16`):

- **Zero superiority margin:** The 56-team / 336-case figure tests strictly against a **zero superiority margin** ($\delta_B = 0$, net gap $0.12 - 0 = 0.12$). Any strictly positive superiority margin ($0 < \delta_B < 0.12$) shrinks the net gap $\Delta_B - \delta_B$, **strictly increases the unrounded rational team requirement, and can increase the rounded integer team count** (for instance, $\delta_B = 0.00001$ raises the exact-quantile requirement from $55.960$ to $55.969$, still rounding to $56$, whereas substantive margins push the integer count well above $56$; for comparison, `DDF.FormationAndCRM.SourceChecks.appendixD_min_teams` shows that $\bar{p} = 0.70$, $m = 10$, $\rho = 0.05$, $\mathrm{DEFF} = 1.45$, and a positive net margin $\Delta_B - \delta_B = 0.10$ at one-sided $\alpha = 0.025$ and $80\%$ power yields $47.7456$ rounded quantiles / $47.79968$ exact quantiles, rounding to at least $48$ teams per arm).
- **Benefit endpoint only:** This calculation powers only the primary benefit contrast; separately powering equivalence intervals, protected-family noninferiority floors, or harm ceilings may require larger samples.
- **Cross-team family structure:** Reusing shared case families across teams invalidates the simple `DEFF` variance formula and requires crossed or mixed-effects analysis matched to actual allocation.

### 8.2 Prespecified Two-Route Familywise Error (FWER) Alpha Splitting (`A07-16`)

Confirmatory protocols may evaluate two distinct success claims while enforcing all six protections:

1. **Superior benefit route:** CRM improves the primary outcome beyond the prespecified superiority margin $\delta_B$ while passing all six protections.
2. **Efficiency / lower-cost route:** CRM falls within a prespecified equivalence interval $(-\epsilon_B, \epsilon_B)$ on the primary outcome while achieving a prespecified worthwhile cost or time saving and passing all six protections.

Whenever a confirmatory trial permits declaring overall success via **either** route, the protocol must prespecify a familywise error rate (FWER) budget split before accessing outcomes:

$$\alpha_{\mathrm{benefit}} + \alpha_{\mathrm{efficiency}} \le \alpha$$

As proved in `DDF.FormationAndCRM.SourceChecks.alternative_routes_fwer_le`, bounding each true-null route's rejection probability by its allocated budget guarantees total FWER $\le \alpha$ across the union of true-null routes without requiring statistical independence between endpoints. Size any real confirmatory trial using the exact tail convention and reduced error budget ($\alpha_{\mathrm{benefit}}$) allocated to its benefit route.

### 8.3 Open Publication and Correction Rule

Publish frozen instructions, task-sampling rationales, analysis plans, deidentified usable datasets where ethical, and all null, mixed, and harmful results. If confirmatory comparisons fail, correct recommendations in training curricula and digital tools alongside the research record.

## 9. Research Ethics and Governance Safeguards

Human-subjects inquiry is governed by informed consent, beneficence, justice, privacy, fair selection, accessible referral, independent governance, and adverse-event review ([*The Belmont Report*](https://www.hhs.gov/ohrp/regulations-and-policy/belmont-report/read-the-belmont-report/index.html), Office for Human Research Protections, HHS). **Obtain the ethics review and local expertise appropriate to each actual study** before collecting participant data.

1. **Separation of research from care and standing:** Participation must stay completely independent of pastoral care, employment, education, housing, benefits, or institutional approval. Care may never depend on finishing a worksheet, disclosing injury, accepting a religious interpretation, or reconciling with an offender.
2. **Exclusion of acute crisis from reflective pilots:** Never recruit persons in active danger, abuse, coercion, medical crisis, psychosis, or self-harm risk into ordinary reflective pilots. Later studies touching clinical risk or safeguarding require qualified clinical and ethics governance, standing external response pathways, clear confidentiality limits, and independent stopping authority (`A07-02`).
3. **Honest privacy limits without zero-signal black boxes (`A07-27`):** In `DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier` (`perfect_privacy_sustainableGains`, `exists_positive_sustainable_gain_iff`), under zero false-alarm allowance ($a = 0$) or perfect informational non-leakage ($s = 1$), the modeled set of sustainable positive deviation gains collapses to $\{0\}$ (zero deterrence of opportunistic breach in the repeated trust game). Research confidentiality must protect participants rigorously while disclosing clear limits and preserving a strictly informative, purpose-limited safety signal to independent safeguarding oversight whenever serious risk appears.
4. **First-report protection alongside coalition-aware corroboration and lossless records (`A07-01`, `A07-03`, `A07-26`):** Protection and statutory reporting begin immediately on a plausible first report at any source-trust level. During formal verification and institutional pilot arms, corroborate multi-report allegations with independent primary records rather than mere coordinated headcount (`CoalitionResistantWhistleblowingAndCompressedRisk`) and retain raw deidentified or custodied primary records rather than overwriting them with summary profiles.
5. **Non-coercive follow-up and adverse-event tracking (`A07-07`):** Monitor rumination, shame collapse, reassurance dependence, coerced forgiveness, delayed clinical care or reporting, wrongful accusation, and institutional closure without shifting proof-of-delivery burdens onto harmed participants.
6. **Cross-language ethics:** Translated studies require local comprehension checks, cultural review, and measurement-equivalence evidence before comparing cross-language estimates.

## 10. Candidate Example Inventory Items (Unvalidated Development Material)

The eight items preserve the candidate wording from `0877abd:books/cognitive-resonance-model/main.tex`, lines 3458–3474. They illustrate the measurement work required under Section 5. They have no validated psychometric, subscale or diagnostic use. Keep responses separate across constructs (`A07-24`).

1. *This event violated what I expected would happen.* (`PE` candidate)
2. *I can name the specific expectation that failed.* (`PE` candidate)
3. *This event threatens the meaning frame I use to understand my life.* (`MG` candidate; future cognitive interviewing may test non-threat pressure wording alongside the original prompt)
4. *I know which source or channel I am trusting.* (`ST` candidate)
5. *I have enough support and stability to process this honestly.* (`CAP` candidate)
6. *I can name one truthful action available to me now.* (`AG` candidate; future cognitive interviewing may test explicit role-authority qualifiers alongside the original prompt)
7. *My current explanation helps me face reality rather than avoid it.* (Truthful-resonance reflection candidate; keep strictly disjoint from downstream trial outcomes)
8. *My current explanation protects someone or something from needed correction.* (False-resonance check candidate; keep strictly disjoint from downstream trial outcomes)
