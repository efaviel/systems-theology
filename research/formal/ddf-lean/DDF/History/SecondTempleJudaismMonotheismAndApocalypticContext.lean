/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.History.CanonFormationAndTextualTransmission
import DDF.History.HistoricalInferenceAndBayesianTestimony
import DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Second Temple Judaism, exclusive worship and apocalyptic context

The primary texts supply
observations about particular recipients, readings and institutions. The proofs
specify which conclusions those observations support under explicit interpretations
and transmission models.
-/

namespace DDF.History.SecondTempleJudaismMonotheismAndApocalypticContext

open DDF.History.CanonFormationAndTextualTransmission
open DDF.History.HistoricalInferenceAndBayesianTestimony
open DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
open DDF.Foundations.CausalGraphsAndProvenance (RankedDAG)
open DDF.Hinges.CreatorVsCommissionedAgentHinge
open DDF.Reality.WorldviewComparisonEngine (BinaryForecast ForecastLevel)
open DDF.Rivals.IslamicClassicalKalamAndTawhid (mediation outcomeLikelihood)
open MeasureTheory ProbabilityTheory

/-! ## 1. The recipient of worship and the scope of agency

The unit of observation is a figure distinguished in discourse from Israel's God.
Deuteronomy 6:4,13 supplies the baseline of worship directed to God. Exodus
23:20-21 supplies a name-bearing envoy. Psalm 148:2,5 includes angels among
created beings. Tobit 12:16 records the hearers falling on their faces in fear,
and 12:17-20 directs their praise to God. The explicit refusals occur in
Apocalypse of Zephaniah 6:14-15 and Revelation 19:10 and 22:8-9. These figures supply a comparative
angelic profile. The later named Metatron in b. Hagigah 15a belongs to the
reception history of the category. The sources describe several different angels.

Philo, Confusion of Tongues 146, calls the Logos God's name, the eldest of his
angels and the great archangel.
Allegorical Interpretation III.96 describes God's shadow and his instrument in
creation. The intermediary reading codes this derivative status as subordination.
1 Enoch 48:5 distinguishes prostration before the chosen figure from praise
of the Lord of Spirits. In 62:2-5,9 the enthroned figure judges and receives
the kings' supplication. The Parables survive in Ethiopic. 11QMelchizedek
(11Q13 II.9-14) uses Psalm 82 for eschatological judgment. It supplies comparative
context outside the scored dossiers. Psalms of Solomon 17:21,26-32 depicts a
Davidic king ruling under God.
The royal homage precedent for this profile is 1 Chronicles 29:20.

1 Corinthians 1:2 and 8:6 supply congregational invocation and a universal
creation formula respectively. Hebrews 1:8-12 applies the psalmist's address
to the founder of earth and heavens to the Son. Philippians 2:9-11 and
Revelation 5:13-14 supply the bestowed name, cosmic homage and shared
acclamation. These Christian texts span the boundary under study. Richard
Bauckham, *Jesus and the God of Israel* (2008), and Larry Hurtado, *Lord Jesus
Christ* (2003), motivate distinct questions about creation, rule and devotion.
The narrow reading treats invocation and joint liturgical address as signs of
exclusive cultic service (latreia). A temple sacrifice to this figure would be a
different observation. The broad reading also accepts royal or judicial homage.

The cited passages are available in [Philo, Confusion](https://adfonteslibrary.org/work-st-philo-the-confusion-of-languages),
[Philo, Allegorical Interpretation](https://ccel.org/ccel/philo/works/works.iii.iv.html),
[1 Enoch](https://www.gutenberg.org/files/77935/77935-h/77935-h.htm),
[Psalms of Solomon](https://ccat.sas.upenn.edu/nets/edition/31-pssal-nets.pdf),
[11Q13](https://www.marquette.edu/maqom/11QMelchizedek.pdf),
[Tobit 12](https://bible.usccb.org/bible/tobit/12) and
[Apocalypse of Zephaniah 6](https://intertextual.bible/read/apocalypse-of-zephaniah/6).
-/

/-- Comparative readings of a figure's relation to Israel's God. -/
inductive AgencyProfile where
  | pureStrictUnitarian | chiefAngel | philonicLogosIntermediary
  | enochicSonOfMan | davidicMessiah | divineIdentityInclusion
  deriving DecidableEq

/-- Observations coded from the texts. A gesture and its recipient's response have separate entries. -/
inductive AgencyFeature where
  | creationSovereignty | creationMediation | congregationalInvocation
  | jointLiturgicalAcclamation | cosmicRulership
  | angelicRefusalOfWorship | divineNameBearing | ontologicalSubordination
  | honorificVeneration | worshipDirectedToGod
  deriving DecidableEq

/-- Textual units used in the scored dossiers. -/
inductive Passage where
  | shema | envoy | createdAngels | raphael | eremiel | fellowServant
  | philoName | philoInstrument | enochHomage | enochJudgment
  | royalHomage | davidicKing | invocation | throughWhom | foundedEarth | bestowedName | lambAcclamation
  deriving DecidableEq

/-- Positive evidence about the distinguished figure. Sovereignty codes direct
address as founder. Mediation codes agency in creation. The Davidic model reads
the king's human descent and appointment as evidence of creaturely dependence.
A blank cell records silence. In particular it supplies no negative ontology. -/
def passageFeatures : Passage → Finset AgencyFeature
  | .shema => {.worshipDirectedToGod}
  | .raphael => {.honorificVeneration, .worshipDirectedToGod}
  | .envoy => {.divineNameBearing}
  | .philoName => {.divineNameBearing, .ontologicalSubordination}
  | .createdAngels => {.ontologicalSubordination}
  | .eremiel => {.honorificVeneration, .angelicRefusalOfWorship}
  | .fellowServant => {.honorificVeneration, .angelicRefusalOfWorship, .worshipDirectedToGod}
  | .philoInstrument => {.creationMediation, .ontologicalSubordination}
  | .throughWhom => {.creationMediation}
  | .foundedEarth => {.creationSovereignty}
  | .enochHomage | .royalHomage => {.honorificVeneration}
  | .enochJudgment => {.cosmicRulership}
  | .davidicKing => {.ontologicalSubordination}
  | .invocation => {.congregationalInvocation}
  | .bestowedName => {.divineNameBearing, .honorificVeneration, .cosmicRulership}
  | .lambAcclamation => {.jointLiturgicalAcclamation, .cosmicRulership}

/-- Each reading starts from the same Israelite confession. The specific dossier
adds the evidence proposed for its distinguished figure. -/
def passages : AgencyProfile → Finset Passage
  | .pureStrictUnitarian => {.shema}
  | .chiefAngel => {.shema, .envoy, .createdAngels, .raphael, .eremiel, .fellowServant}
  | .philonicLogosIntermediary => {.shema, .philoName, .philoInstrument}
  | .enochicSonOfMan => {.shema, .enochHomage, .enochJudgment}
  | .davidicMessiah => {.shema, .royalHomage, .davidicKing}
  | .divineIdentityInclusion => {.shema, .invocation, .throughWhom, .foundedEarth, .bestowedName, .lambAcclamation}

/-- All observations in the dossier assigned to a reading. -/
def features (p : AgencyProfile) : Finset AgencyFeature :=
  (passages p).biUnion passageFeatures

/-- Whether accepted royal and judicial homage count alongside cultic address. -/
inductive WorshipSense where
  | cultic | honorific
  deriving DecidableEq

/-- Apply the narrow operational definition to observable acts of address. -/
def exclusiveCulticWorship (observed : Finset AgencyFeature) : Bool :=
  decide (AgencyFeature.congregationalInvocation ∈ observed) ||
    decide (AgencyFeature.jointLiturgicalAcclamation ∈ observed)

/-- A refused approach cannot qualify as accepted homage. The test has no access
to a profile name, a doctrinal verdict or the subordination field. -/
def acceptsWorship (sense : WorshipSense) (observed : Finset AgencyFeature) : Bool :=
  decide (AgencyFeature.angelicRefusalOfWorship ∉ observed) &&
    (exclusiveCulticWorship observed ||
      (decide (sense = .honorific) && decide (AgencyFeature.honorificVeneration ∈ observed)))

/-- Accepted cultic address together with sovereignty in creation and cosmic rule. -/
def identitySignature (observed : Finset AgencyFeature) : Bool :=
  acceptsWorship .cultic observed && decide (AgencyFeature.creationSovereignty ∈ observed) &&
    decide (AgencyFeature.cosmicRulership ∈ observed)

/-- The public gesture and the extent of rule can be observed with the
recipient's status and the character of the ritual left open. -/
def publicHomageAndRule (observed : Finset AgencyFeature) : Bool × Bool :=
  (acceptsWorship .honorific observed, decide (AgencyFeature.cosmicRulership ∈ observed))

/-- For any dossier, the identity signature requires an unrefused cultic address,
sovereignty in creation and cosmic rule. -/
theorem identitySignature_iff (observed : Finset AgencyFeature) :
    identitySignature observed = true ↔
      .angelicRefusalOfWorship ∉ observed ∧
      (.congregationalInvocation ∈ observed ∨ .jointLiturgicalAcclamation ∈ observed) ∧
      .creationSovereignty ∈ observed ∧ .cosmicRulership ∈ observed := by
  simp [identitySignature, acceptsWorship, exclusiveCulticWorship, and_assoc]

/-- The four features available to an observer of delegated creation, name, homage and rule. -/
def agencyMarkers : Finset AgencyFeature :=
  {.creationMediation, .divineNameBearing, .honorificVeneration, .cosmicRulership}

/-- Wherever cosmic rule is observed, the four agency markers can be held fixed
while the identity signature varies. This includes every dossier containing all four. -/
theorem agency_markers_underdetermine_identity (observed : Finset AgencyFeature)
    (rule : .cosmicRulership ∈ observed) :
    ∃ a b : Finset AgencyFeature,
      a ∩ agencyMarkers = observed ∩ agencyMarkers ∧ b ∩ agencyMarkers = observed ∩ agencyMarkers ∧
      identitySignature a = false ∧ identitySignature b = true := by
  let refused := insert .angelicRefusalOfWorship observed
  let included := insert .creationSovereignty
    (insert .congregationalInvocation (observed.erase .angelicRefusalOfWorship))
  refine ⟨refused, included, ?_, ?_, ?_, ?_⟩
  · ext f
    cases f <;> simp [agencyMarkers, refused]
  · ext f
    cases f <;> simp [agencyMarkers, included]
  · simp [identitySignature, acceptsWorship, refused]
  · simp [identitySignature_iff, included, rule]

/-- Removing a recorded refusal changes the honorific reading of an attempted prostration. -/
theorem refusal_ablation (observed : Finset AgencyFeature)
    (gesture : .honorificVeneration ∈ observed) (refusal : .angelicRefusalOfWorship ∈ observed) :
    acceptsWorship .honorific observed = false ∧
      acceptsWorship .honorific (observed.erase .angelicRefusalOfWorship) = true := by
  simp [acceptsWorship, refusal, Finset.mem_erase, gesture,
    show AgencyFeature.honorificVeneration ≠ .angelicRefusalOfWorship by decide]

/-- Eremiel and the fellow servant explicitly refuse the approach recorded in their dossiers. -/
theorem chief_angel_refusal_ablation :
    acceptsWorship .honorific (features .chiefAngel) = false ∧
      acceptsWorship .honorific ((features .chiefAngel).erase .angelicRefusalOfWorship) = true :=
  refusal_ablation _ (by decide) (by decide)

/-- Two interior Bernoulli forecasts, ordered by the probability of an affirmative report. -/
structure ForecastScale where
  low : BinaryForecast
  high : BinaryForecast
  ordered : low.yes < high.yes

/-- Hinge 3's illustrative affirmative forecasts are one quarter and three quarters. -/
noncomputable def calibratedScale : ForecastScale :=
  ⟨ForecastLevel.low.forecast, ForecastLevel.high.forecast, by norm_num [ForecastLevel.forecast]⟩

/-- The exercise question concerns creation by right. Instrumental mediation alone leaves it open. -/
def supportsTest (sense : WorshipSense) (observed : Finset AgencyFeature) : Trial → Bool
  | .identity => acceptsWorship sense observed
  | .mediation => decide (.creationSovereignty ∈ observed)

/-- Both reports condition on the same background. The Creator reading always uses the
inclusion dossier. The commissioned reading always uses the specified rival dossier. -/
noncomputable def profileInquiry (scale : ForecastScale) (sense : WorshipSense) (rival : AgencyProfile) :
    Inquiry Trial := sharedInquiry fun t => {
  question := match t with
    | .identity => .divineIdentity
    | .mediation => .exercise mediation
  forecast := fun h =>
    let p := match h with
      | .selfRevelation => AgencyProfile.divineIdentityInclusion
      | .commissioned => rival
    if supportsTest sense (features p) t then scale.high else scale.low }

/-- An affirmative identity report scored on its own. -/
def worshipReport : Dossier Trial := affirmative {.identity}

/-- Two conditionally independent affirmative reports of worship and creation by right. -/
def jointReports : Dossier Trial := affirmative {.identity, .mediation}

/-- An adverse answer to the same identity question. -/
def adverseReport : Dossier Trial := ⟨{.identity}, fun _ => false⟩

/-- The Parables and the royal dossier both permit homage under the broad reading. -/
def homageRivals : Finset AgencyProfile := {.enochicSonOfMan, .davidicMessiah}

/-- The three rival dossiers used in the two-question inquiry. -/
def culticRivals : Finset AgencyProfile := insert .philonicLogosIntermediary homageRivals

/-- Equal forecasts for honorific worship leave the entire coding premium in the agent's favor. -/
theorem honorific_agent_wins (scale : ForecastScale) (rival : AgencyProfile) (hr : rival ∈ homageRivals)
    (K : CodeLengths) :
    let I := profileInquiry scale .honorific rival
    prerogativeBF I worshipReport = 1 ∧ creatorOdds I K worshipReport = 1 / (2 : ℝ) ^ K.extraBits ∧
      UniqueWinner I K worshipReport H_agent := by
  let I := profileInquiry scale .honorific rival
  have shared : SharedEvidence I := sharedInquiry_agrees _
  have yes : supportsTest .honorific (features rival) .identity = true := by
    cases rival <;> revert hr <;> decide
  have factor : prerogativeBF I worshipReport = 1 := by
    have inclusion : supportsTest .honorific (features .divineIdentityInclusion) .identity = true := by decide
    simp [I, prerogativeBF, worshipReport, affirmative, reportBF, profileInquiry, sharedInquiry,
      H_creator, H_agent, outcomeLikelihood, inclusion, yes, scale.high.yes_pos.ne']
  exact ⟨factor, (odds_after_shared_evidence I K worshipReport shared).trans (by rw [factor]),
    (unique_agent_iff ..).2 ((agent_leads_iff I K worshipReport shared).2
      (factor.trans_lt (penalty_gt_one K)))⟩

/-- Both affirmative factors use the ordered forecasts. The adverse factor uses their complements.
The Philonic observation of instrumental mediation receives the low forecast for creation by right. -/
theorem cultic_report_factors (scale : ForecastScale) (rival : AgencyProfile) (hr : rival ∈ culticRivals) :
    let I := profileInquiry scale .cultic rival
    let ratio := scale.high.yes / scale.low.yes
    1 < ratio ∧ prerogativeBF I worshipReport = ratio ∧ prerogativeBF I jointReports = ratio ^ 2 ∧
      reportBF I adverseReport .identity = (1 - scale.high.yes) / (1 - scale.low.yes) := by
  let I := profileInquiry scale .cultic rival
  have contrast (t : Trial) : supportsTest .cultic (features .divineIdentityInclusion) t = true ∧
      supportsTest .cultic (features rival) t = false := by
    cases rival <;> cases t <;> revert hr <;> decide
  have score (D : Dossier Trial) (t : Trial) : reportBF I D t =
      if D.reported t then scale.high.yes / scale.low.yes
      else (1 - scale.high.yes) / (1 - scale.low.yes) := by
    cases h : D.reported t <;>
      simp [I, reportBF, profileInquiry, sharedInquiry, H_creator, H_agent, h, outcomeLikelihood,
        (contrast t).1, (contrast t).2]
  refine ⟨(one_lt_div scale.low.yes_pos).2 scale.ordered, ?_, ?_, score adverseReport .identity⟩
  · simp [prerogativeBF, worshipReport, affirmative, score, I]
  · simp [prerogativeBF, jointReports, affirmative, score, I, pow_two,
      show Trial.identity ≠ .mediation by decide]
    ring

/-- With two extra bits, the independent second report takes the creator odds from 3/4 to 9/4.
The last equality scores a negative answer under the original orientation. -/
def TrialVerdict (rival : AgencyProfile) : Prop :=
  let I := profileInquiry calibratedScale .cultic rival
  prerogativeBF I worshipReport = 3 ∧ creatorOdds I trialCode worshipReport = 3 / 4 ∧
    UniqueWinner I trialCode worshipReport H_agent ∧
    prerogativeBF I jointReports = 9 ∧ creatorOdds I trialCode jointReports = 9 / 4 ∧
    UniqueWinner I trialCode jointReports H_creator ∧ reportBF I adverseReport .identity = 1 / 3

/-- Each calibrated comparison crosses Hinge 3's exact threshold of four only on the joint panel. -/
theorem calibrated_trial_verdict (rival : AgencyProfile) (hr : rival ∈ culticRivals) : TrialVerdict rival := by
  let I := profileInquiry calibratedScale .cultic rival
  have shared : SharedEvidence I := sharedInquiry_agrees _
  obtain ⟨_, oneReport, bothReports, adverse⟩ := cultic_report_factors calibratedScale rival hr
  norm_num [calibratedScale, ForecastLevel.forecast] at oneReport bothReports adverse
  change prerogativeBF I worshipReport = 3 at oneReport
  change prerogativeBF I jointReports = 9 at bothReports
  have singleOdds : creatorOdds I trialCode worshipReport = 3 / 4 := by
    rw [odds_after_shared_evidence _ _ _ shared, oneReport]
    norm_num [trialCode]
  have bothOdds : creatorOdds I trialCode jointReports = 9 / 4 := by
    rw [odds_after_shared_evidence _ _ _ shared, bothReports]
    norm_num [trialCode]
  refine ⟨oneReport, singleOdds, (unique_agent_iff ..).2 (singleOdds.trans_lt (by norm_num)),
    bothReports, bothOdds, (unique_creator_iff ..).2 ?_, adverse⟩
  apply (exact_discriminating_evidence I trialCode jointReports shared).2
  rw [bothReports]
  norm_num [trialCode]

/-- Textual classifications, observational underdetermination, and the resulting Hinge 3 verdicts. -/
structure WorshipBoundary : Prop where
  commonWorship : ∀ p, AgencyFeature.worshipDirectedToGod ∈ features p
  narrow : ∀ p, acceptsWorship .cultic (features p) = true ↔ p = .divineIdentityInclusion
  broad : ∀ p, acceptsWorship .honorific (features p) = true ↔
    p = .enochicSonOfMan ∨ p = .davidicMessiah ∨ p = .divineIdentityInclusion
  signature : ∀ p, identitySignature (features p) = true ↔ p = .divineIdentityInclusion
  creationAndName : ∀ p,
    (AgencyFeature.creationMediation ∈ features p ∧ AgencyFeature.divineNameBearing ∈ features p) ↔
      p = .philonicLogosIntermediary ∨ p = .divineIdentityInclusion
  refusal : ∀ p, AgencyFeature.angelicRefusalOfWorship ∈ features p ↔ p = .chiefAngel
  subordination : ∀ p, AgencyFeature.ontologicalSubordination ∈ features p ↔
    p = .chiefAngel ∨ p = .philonicLogosIntermediary ∨ p = .davidicMessiah
  ablation : acceptsWorship .honorific (features .chiefAngel) = false ∧
    acceptsWorship .honorific ((features .chiefAngel).erase .angelicRefusalOfWorship) = true
  agencyCompletions : ∀ observed : Finset AgencyFeature, .cosmicRulership ∈ observed →
    ∃ a b : Finset AgencyFeature,
      a ∩ agencyMarkers = observed ∩ agencyMarkers ∧ b ∩ agencyMarkers = observed ∩ agencyMarkers ∧
      identitySignature a = false ∧ identitySignature b = true
  underdetermination : ¬ ∃ rule : Bool × Bool → Bool, ∀ p : AgencyProfile,
    rule (publicHomageAndRule (features p)) = identitySignature (features p)
  honorific : ∀ scale rival, rival ∈ homageRivals → ∀ K : CodeLengths,
    UniqueWinner (profileInquiry scale .honorific rival) K worshipReport H_agent
  cultic : ∀ rival, rival ∈ culticRivals → TrialVerdict rival

/-- The source dossiers separate accepted cultic address, delegated agency and refused homage. -/
theorem second_temple_worship_boundary_separates_profiles : WorshipBoundary := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, chief_angel_refusal_ablation, agency_markers_underdetermine_identity, ?_,
    fun scale rival hr K => (honorific_agent_wins scale rival hr K).2.2, calibrated_trial_verdict⟩
  any_goals (intro p; cases p <;> decide)
  rintro ⟨rule, fits⟩
  have enoch : rule (true, true) = false := fits .enochicSonOfMan
  have inclusion : rule (true, true) = true := fits .divineIdentityInclusion
  exact Bool.noConfusion (enoch.symm.trans inclusion)

#ddf_witness second_temple_worship_boundary_separates_profiles :
    (¬ ∃ rule : Bool × Bool → Bool, ∀ p : AgencyProfile,
      rule (publicHomageAndRule (features p)) = identitySignature (features p)) ∧
    publicHomageAndRule (features .enochicSonOfMan) = publicHomageAndRule (features .divineIdentityInclusion) ∧
    identitySignature (features .enochicSonOfMan) ≠ identitySignature (features .divineIdentityInclusion) ∧
    (acceptsWorship .honorific (features .chiefAngel) = false ∧
      acceptsWorship .honorific ((features .chiefAngel).erase .angelicRefusalOfWorship) = true) ∧
    prerogativeBF (profileInquiry calibratedScale .honorific .davidicMessiah) worshipReport = 1 ∧
    UniqueWinner (profileInquiry calibratedScale .honorific .davidicMessiah) trialCode worshipReport H_agent ∧
    creatorOdds (profileInquiry calibratedScale .cultic .enochicSonOfMan) trialCode worshipReport = 3 / 4 ∧
    creatorOdds (profileInquiry calibratedScale .cultic .enochicSonOfMan) trialCode jointReports = 9 / 4 ∧
    reportBF (profileInquiry calibratedScale .cultic .enochicSonOfMan) adverseReport .identity = 1 / 3 ∧
    .creationMediation ∈ features .philonicLogosIntermediary ∧
    supportsTest .cultic (features .philonicLogosIntermediary) .mediation = false ∧
    TrialVerdict .philonicLogosIntermediary := by
  have boundary := second_temple_worship_boundary_separates_profiles
  obtain ⟨_, singleOdds, _, _, jointOdds, _, adverse⟩ := boundary.cultic .enochicSonOfMan (by decide)
  obtain ⟨neutral, _, agent⟩ := honorific_agent_wins calibratedScale .davidicMessiah (by decide) trialCode
  exact ⟨boundary.underdetermination, by decide, by decide, boundary.ablation, neutral, agent,
    singleOdds, jointOdds, adverse, by decide, by decide, boundary.cultic _ (by decide)⟩

/-! ## 2. Manuscript affinities, crossing readings and anchor recovery

The four comparison categories describe affinities of a work or an individual reading. A cave is
a findspot. MT is a recension, and the Hebrew Vorlage of the Old Greek is inferred
through a translation. Emanuel Tov, *The Greek and Hebrew Bible* (1999), pp. 363-364,
compares both Jeremiah fragments with the short edition. 4QJerᵇ (4Q71) supports
the shorter ordering in Jeremiah 10 on editorial reconstruction. Below, both
scored readings come from a single fragment, 4QJerᵈ (4Q72a).

At MT Jer 43:6 / Greek 50:6, the title of Nebuzaradan is absent from the Greek
and 4Q72a. At MT 43:9 / Greek 50:9, 4Q72a and MT have the relative element
*asher* before the entrance phrase. The Greek lacks a corresponding relative.
The second row codes only that element, including its translational uncertainty.
Crossing positive supports contradict a tree if both markers are treated as unique,
inherited innovations. A two-exemplar copying network reproduces all six cells
with a double-parent tip at the intersection. Polarity, translation, editorial
change and repeated loss remain historical questions. Each of the three singleton
deletions repairs the representation, so the repair size cannot identify a scribe.
Tov assigns 4Q72a to Edition I. Treating the MT title as an addition, or the Greek
relative as an omission, gives a tree on all three tips. The two recodings test
separate decisions about the direction of change.

4Q70 (4QJerᵃ), 4Q22 (4QpaleoExodᵐ), and 11Q1 (11QpaleoLevᵃ) illustrate
MT-like, pre-Samaritan and non-aligned evidence respectively. The Greek affinity
of 4Q51 (4QSamᵃ) applies, for example, to Goliath's height at 1 Sam 17:4.
In this four-way classification 1QIsaᵃ is nonaligned and also exhibits extensive
distinctive spelling. The orthographic flag records a separately documented scribal practice.

The manuscript designations follow the [DJD index](https://orion.huji.ac.il/resources/djd/djdall.shtml).
Readings and classifications follow [Tov on Jeremiah](https://www.emanueltov.info/docs/papers/24.jer.1999.pdf),
the [Hebrew and Greek alignment](https://martijnnaaijer.github.io/mt_dss_jeremiah/) and
[Tov on the Judaean Desert texts](https://www.emanueltov.info/docs/varia/230.didactic.pdf)
and his [classification of 1QIsaᵃ, pp. 132-133](https://doi.org/10.1163/2589255X-bja10044).
-/

/-- Four textual affinities at the scale specified for each witness. -/
inductive TextualAffinity where
  | protoMasoretic | preSamaritan | oldGreekVorlage | nonaligned
  deriving DecidableEq

/-- Identified manuscripts used to illustrate the comparison categories. -/
inductive Scroll where
  | jerA | jerB | jerD | paleoExodusM | samuelA | isaiahA | paleoLeviticusA
  deriving DecidableEq

/-- Affinity of the cited reading or manuscript. Samuel's entry concerns 1 Sam 17:4. -/
def citedAffinity : Scroll → TextualAffinity
  | .jerA => .protoMasoretic
  | .paleoExodusM => .preSamaritan
  | .jerB | .jerD | .samuelA => .oldGreekVorlage
  | .paleoLeviticusA | .isaiahA => .nonaligned

/-- Positive evidence of the distinctive scribal spelling discussed for 1QIsaᵃ. -/
def distinctiveOrthography : Scroll → Bool
  | .isaiahA => true
  | _ => false

/-- Three comparison streams at the Jeremiah loci. -/
inductive Stream where
  | mt | oldGreek | dss
  deriving DecidableEq

instance : Fintype Stream :=
  ⟨{.mt, .oldGreek, .dss}, by intro s; cases s <;> decide⟩

/-- The two readings whose polarity can be varied independently. -/
inductive JeremiahMarker where
  | omitsTitle | retainsRelative
  deriving DecidableEq

instance : Fintype JeremiahMarker :=
  ⟨{.omitsTitle, .retainsRelative}, by intro m; cases m <;> decide⟩

/-- Positive supports under the initial coding of both readings. -/
def jeremiahRows : JeremiahMarker → Finset Stream
  | .omitsTitle => {.oldGreek, .dss}
  | .retainsRelative => {.mt, .dss}

/-- The six attested cells under the initial polarity. -/
def jeremiahTable (m : JeremiahMarker) (s : Stream) : Bool := decide (s ∈ jeremiahRows m)

/-- Reverse one marker throughout the table, holding every witness and the other marker fixed. -/
def repolarizedRows (flip m : JeremiahMarker) : Finset Stream :=
  if m = flip then Finset.univ \ jeremiahRows m else jeremiahRows m

/-- Reversing the title yields MT alone. Reversing the relative yields Old Greek alone. -/
theorem repolarized_supports :
    repolarizedRows .omitsTitle .omitsTitle = {.mt} ∧
    repolarizedRows .retainsRelative .retainsRelative = {.oldGreek} := by decide

/-- Either single polarity flip yields nested supports and a tree realizing all markers
on all three surviving tips. Each innovation has one origin on this tree. -/
theorem repolarization_resolves (flip : JeremiahMarker) :
    Laminar (catalogue (fun m s => decide (s ∈ repolarizedRows flip m))) ∧
    HasResolvedMarkedStemma (restrictedTable (repolarizedRows flip) ∅) := by
  constructor
  · unfold Laminar
    cases flip <;> decide
  · apply (tip_deletion_repairs_stemma_iff_hits_crossing_triples _ ∅ ⟨.mt, by simp⟩).2
    intro a b ⟨i, j, k⟩
    unfold TipTriple.Crosses
    revert a b i j k
    cases flip <;> decide

/-- Sensitivity analysis for the two rows above, followed by absence of
"son of Shaphan" (Jer 43:6) and of "house of Pharaoh" (43:9) in the
published alignment. These rows need not be independent changes. -/
def extendedRows (i : Fin 4) : Finset Stream :=
  ![jeremiahRows .omitsTitle, jeremiahRows .retainsRelative,
    {.oldGreek,.dss}, {.dss}] i

/-- Bit i complements row i for all streams simultaneously. -/
def orientedRows (mask : Fin 16) (i : Fin 4) : Finset Stream :=
  if mask.val.testBit i.val then Finset.univ \ extendedRows i else extendedRows i

def compatibleOrientation (mask : Fin 16) : Prop :=
  Laminar (catalogue (fun i s => decide (s ∈ orientedRows mask i)))

instance (mask : Fin 16) : Decidable (compatibleOrientation mask) := by
  unfold compatibleOrientation Laminar
  infer_instance

set_option maxHeartbeats 2000000 in
theorem six_orientations :
    (Finset.univ.filter compatibleOrientation) = ({2,3,5,6,7,15} : Finset (Fin 16)) := by
  decide +kernel

theorem orientation_count :
    (Finset.univ.filter compatibleOrientation).card = 6 ∧
    ¬ compatibleOrientation 1 ∧ compatibleOrientation 2 := by
  rw [six_orientations]
  decide +kernel

/-- Both the comparison table and the probability register use these coordinates. -/
def Stream.slot : Stream → Fin 3
  | .mt => 0
  | .dss => 1
  | .oldGreek => 2

/-- Exemplar contributing the positive reading in the mixed-copy realization. -/
def markerDonor : JeremiahMarker → Bool
  | .omitsTitle => true
  | .retainsRelative => false

private theorem rows_cross : (TipTriple.mk Stream.dss .oldGreek .mt).Crosses
    (jeremiahRows .omitsTitle) (jeremiahRows .retainsRelative) := by
  unfold TipTriple.Crosses
  decide

private theorem jeremiah_not_laminar : ¬ Laminar (catalogue jeremiahTable) := by
  have member (m : JeremiahMarker) : jeremiahRows m ∈ catalogue jeremiahTable :=
    mem_catalogue.mpr (Or.inr (Or.inr ⟨m, by ext i; simp [jeremiahTable]⟩))
  intro lam
  rcases lam _ (member .omitsTitle) _ (member .retainsRelative) .dss
      rows_cross.1.1 rows_cross.1.2 with h | h
  · exact rows_cross.2.1.2 (h rows_cross.2.1.1)
  · exact rows_cross.2.2.2 (h rows_cross.2.2.1)

private theorem jeremiah_hits (D : Finset Stream) :
    HitsCrossingTriples jeremiahRows D ↔ D.Nonempty := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h _ _ _ rows_cross
    exact ⟨i, (Finset.mem_inter.mp hi).1⟩
  · rintro ⟨i, hi⟩ a b ⟨shared, left, right⟩ h
    have allThree : ∀ x y z : Stream, x ≠ y → x ≠ z → y ≠ z →
        (TipTriple.mk x y z).tips = Finset.univ := by decide
    have covers := allThree shared left right
      (by rintro rfl; exact h.2.1.2 h.1.2) (by rintro rfl; exact h.2.2.2 h.1.1)
      (by rintro rfl; exact h.2.1.2 h.2.2.1)
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, covers ▸ Finset.mem_univ i⟩⟩

/-- What the two Jeremiah readings imply about copying, conditional on marker polarity. -/
structure JeremiahObstruction : Prop where
  crossing : (TipTriple.mk Stream.dss .oldGreek .mt).Crosses
    (jeremiahRows .omitsTitle) (jeremiahRows .retainsRelative)
  mixedFit : ∀ m s, jeremiahTable m s = collation (fun t : Stream => MixedCopy.Node.copy t.slot)
    (fun k => MixedCopy.error Finset.univ (markerDonor k)) m s
  doubleParent : ∀ s : Stream,
    ((MixedCopy.network Finset.univ).edges (.exemplar false) (.copy s.slot) ∧
     (MixedCopy.network Finset.univ).edges (.exemplar true) (.copy s.slot)) ↔ s = .dss
  nonlaminar : ¬ Laminar (catalogue jeremiahTable)
  noTree : ∀ {W : Type} {G : RankedDAG W}, Stemma G → ∀ (tip : Stream → W)
    (errors : JeremiahMarker → ConjunctiveError G), collation tip errors ≠ jeremiahTable
  localization : ∀ D : Finset Stream, (∃ i, i ∉ D) →
    (HasResolvedMarkedStemma (restrictedTable jeremiahRows D) ↔ 1 ≤ D.card)
  price : ∀ s : Stream, ({s} : Finset Stream).card = 1 ∧
    HasResolvedMarkedStemma (restrictedTable jeremiahRows {s})
  polarityFlip : ∀ flip, Laminar (catalogue (fun m s => decide (s ∈ repolarizedRows flip m))) ∧
    HasResolvedMarkedStemma (restrictedTable (repolarizedRows flip) ∅)

private theorem jeremiah_obstruction : JeremiahObstruction := by
  refine ⟨rows_cross, ?_, ?_, jeremiah_not_laminar, ?_, ?_, ?_, repolarization_resolves⟩
  · intro m s
    cases m <;> cases s <;> rfl
  · intro s
    change (MixedCopy.link _ _ _ = true ∧ MixedCopy.link _ _ _ = true) ↔ _
    cases s <;> decide
  · intro W G tree tips errors same
    exact jeremiah_not_laminar (same ▸ laminar_of_stemma tree tips errors)
  · intro D survivor
    exact (tip_deletion_repairs_stemma_iff_hits_crossing_triples _ _ survivor).trans
      ((jeremiah_hits D).trans Finset.card_pos.symm)
  · intro s
    have kept : ∃ i : Stream, i ∉ ({s} : Finset Stream) := by cases s <;> decide
    exact ⟨Finset.card_singleton s,
      (tip_deletion_repairs_stemma_iff_hits_crossing_triples _ _ kept).2
        ((jeremiah_hits _).2 ⟨s, Finset.mem_singleton_self s⟩)⟩

/-- The three slots concern the same binary reading in a specified edition. The DSS
slot is a single identified Hebrew witness. Each law is conditional on one of the
two rival readings being original. Each stream can have its own error rates. -/
structure AnchorExperiment where
  original : Measure (Fin 3 → Bool)
  rival : Measure (Fin 3 → Bool)
  independentOriginal : iIndepSet affirms original
  independentRival : iIndepSet affirms rival
  supported : ∀ i : Fin 3, 0 < rival.real (affirms i)
  informative : ∀ i : Fin 3, rival.real (affirms i) < original.real (affirms i)

/-- Likelihood ratio for one readable witness. -/
noncomputable def singleFactor (P : AnchorExperiment) (i : Fin 3) : ℝ :=
  P.original.real (affirms i) / P.rival.real (affirms i)

/-- Likelihood ratio for agreement on the selected slots. -/
noncomputable def registerFactor (P : AnchorExperiment) (R : Finset (Fin 3)) : ℝ :=
  P.original.real (unanimous R affirms) / P.rival.real (unanimous R affirms)

/-- Likelihood ratio using all three slots. -/
noncomputable def pooledFactor (P : AnchorExperiment) : ℝ :=
  registerFactor P Finset.univ

/-- Conditional probability of the selected reading from its prior odds and the
likelihood ratio for the observed agreement. -/
noncomputable def anchorConfidence (priorOdds factor : ℝ) : ℝ :=
  priorOdds * factor / (1 + priorOdds * factor)

private theorem register_factorization (P : AnchorExperiment) (R : Finset (Fin 3)) :
    registerFactor P R = ∏ i ∈ R, singleFactor P i := by
  obtain ⟨_, h⟩ := independent_register_factor P.original P.rival P.independentOriginal
    P.independentRival R (fun i _ => P.supported i)
  exact h

private theorem confidence_increases {prior a b : ℝ} (hp : 0 < prior) (ha : 0 < a) (hab : a < b) :
    anchorConfidence prior a < anchorConfidence prior b := by
  have hb := ha.trans hab
  have gain := mul_lt_mul_of_pos_left hab hp
  unfold anchorConfidence
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [gain]

private theorem register_gain_iff (P : AnchorExperiment) (prior : ℝ) (hp : 0 < prior)
    (R : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ R) :
    anchorConfidence prior (singleFactor P i) < anchorConfidence prior (registerFactor P R) ↔
      1 < R.card := by
  have informative (j : Fin 3) : 1 < singleFactor P j :=
    (one_lt_div (P.supported j)).2 (P.informative j)
  have positive := zero_lt_one.trans (informative i)
  rw [register_factorization, ← Finset.mul_prod_erase R _ hi]
  have count := Finset.card_erase_of_mem hi
  by_cases another : (R.erase i).Nonempty
  · have size := Finset.card_pos.mpr another
    have gain : 1 < ∏ k ∈ R.erase i, singleFactor P k := by
      simpa only [Finset.prod_const_one] using Finset.prod_lt_prod_of_nonempty₀
        (f := fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one) (fun k _ => informative k) another
    exact iff_of_true (confidence_increases hp positive (lt_mul_of_one_lt_right positive gain))
      (by omega)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp another
    rw [empty, Finset.card_empty] at count
    simp [empty, show ¬ 1 < R.card by omega]

/-- Under equal, symmetric error rates the correctness bits have this product law.
Summing the winning words gives reconstruction accuracy before any reports arrive. -/
noncomputable def majorityAccuracy (p : ℝ) : ℝ :=
  let mass := fun good : Bool => if good then p else 1 - p
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    if (a && b) || (a && c) || (b && c) then mass a * mass b * mass c else 0

/-- The majority polynomial is exactly the mass of a correct majority under the
three-coordinate interview law, including at either endpoint of the unit interval. -/
theorem majority_measure_identity (p : unitInterval) :
    (interviewLaw p 3).real {ω | (ω 0 && ω 1) || (ω 0 && ω 2) || (ω 1 && ω 2)} =
      majorityAccuracy p.val := by
  let μ := interviewLaw p 3
  let _ : IsProbabilityMeasure μ := (interviewLaw_spec p 3).1
  let wins (ω : Fin 3 → Bool) := (ω 0 && ω 1) || (ω 0 && ω 2) || (ω 1 && ω 2)
  let S := Finset.univ.filter fun ω => wins ω = true
  have event : {ω | wins ω = true} = (S : Set (Fin 3 → Bool)) := by ext ω; simp [S]
  let weight (ω : Fin 3 → Bool) := if wins ω then μ.real {ω} else 0
  let words : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    ((Equiv.refl Bool).prodCongr (finTwoArrowEquiv Bool).symm).trans
      (Fin.consEquiv (n := 2) (fun _ => Bool))
  have point (ω : Fin 3 → Bool) :
      μ.real {ω} = ∏ i, if ω i then p.val else 1 - p.val := by
    change (interviewLaw p 3).real {ω} = _
    rw [measureReal_def, interviewLaw, Measure.pi_singleton, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (bernoulliMeasure true false p).real {ω i} = _
    cases ω i <;> simp
  change μ.real {ω | wins ω = true} = _
  calc
    _ = ∑ ω, weight ω := by
      rw [event, ← sum_measureReal_singleton]
      simp only [S, Finset.sum_filter, weight]
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, weight (words (a, b, c)) := by
      rw [← words.sum_comp weight]
      simp only [Fintype.sum_prod_type]
    _ = majorityAccuracy p.val := by
      simp only [weight, point, Fin.prod_univ_three]
      rfl

private theorem majority_gain (p : ℝ) (better : 1 / 2 < p) (fallible : p < 1) :
    majorityAccuracy p - p = p * (1 - p) * (2 * p - 1) ∧ p < majorityAccuracy p := by
  have gap : majorityAccuracy p - p = p * (1 - p) * (2 * p - 1) := by
    simp [majorityAccuracy]
    ring
  refine ⟨gap, sub_pos.mp (gap ▸ ?_)⟩
  exact mul_pos (mul_pos (by linarith) (sub_pos.mpr fallible)) (by linarith)

private theorem copies_have_one_mass (p : unitInterval) :
    (literaryLaw p 3).real (allAffirm 3) = p.val := by
  simp [allAffirm, literary_likelihood]

/-- Symmetric three-quarter accuracy used for the finite confidence comparisons. -/
noncomputable def witnessAccuracy : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

/-- Conditional confidence at even prior odds after three affirmative reports under a given law. -/
noncomputable def threeReportConfidence (law : unitInterval → (k : ℕ) → Measure (Fin k → Bool))
    (p : unitInterval) : ℝ :=
  anchorConfidence 1 ((law p 3).real (allAffirm 3) / (law (unitInterval.symm p) 3).real (allAffirm 3))

/-- A possible shared Edition I exemplar for the Old Greek and DSS streams. -/
def editionSource : Stream → Fin 3
  | .mt => 0
  | .oldGreek | .dss => 1

/-- Agreement among documents whose source coordinates have independent conditional laws. -/
noncomputable def sourceConfidence (p : unitInterval) (source : Stream → Fin 3) : ℝ :=
  let E := unanimous Finset.univ (fun s => affirms (source s))
  anchorConfidence 1 ((interviewLaw p 3).real E / (interviewLaw (unitInterval.symm p) 3).real E)

/-- Under a common calibration each distinct source contributes one likelihood factor. -/
theorem source_confidence_by_image (p : unitInterval) (better : 1 / 2 < p.val) (fallible : p.val < 1)
    (source : Stream → Fin 3) :
    sourceConfidence p source =
      anchorConfidence 1 ((p.val / (1 - p.val)) ^ (Finset.univ.image source).card) := by
  obtain ⟨_, factor, _, _⟩ := factor_by_distinct_sources _ _ (interviewLaw_spec p 3).2.1
    (interviewLaw_spec (unitInterval.symm p) 3).2.1 Finset.univ source better fallible
    (fun j _ => (interviewLaw_spec p 3).2.2 j)
    (fun j _ => ((interviewLaw_spec (unitInterval.symm p) 3).2.2 j).trans (unitInterval.coe_symm_eq _))
  exact congrArg (anchorConfidence 1) factor

/-- Posterior confidence with one copied source, two sources sharing an edition, and three interviews. -/
def CopyComparison : Prop :=
  let full := threeReportConfidence literaryLaw witnessAccuracy
  let partialCopy := sourceConfidence witnessAccuracy editionSource
  let independent := threeReportConfidence interviewLaw witnessAccuracy
  full = 3 / 4 ∧ partialCopy = 9 / 10 ∧ independent = 27 / 28 ∧
    full < independent ∧ partialCopy < independent

/-- Faithful repetition and a shared exemplar each reduce confidence relative to three interviews. -/
theorem copied_stream_bounds : CopyComparison := by
  let p := witnessAccuracy
  have better : 1 / 2 < p.val := by norm_num [p, witnessAccuracy]
  have fallible : p.val < 1 := by norm_num [p, witnessAccuracy]
  obtain ⟨support, oneSource, _⟩ := group_claim_vs_interviews p better fallible (by decide : 0 < 3)
  have full : threeReportConfidence literaryLaw p = 3 / 4 := by
    change anchorConfidence 1 (protocolFactor literaryLaw p 3 support) = _
    rw [oneSource]
    norm_num [anchorConfidence, p, witnessAccuracy]
  have two : sourceConfidence p editionSource = 9 / 10 := by
    rw [source_confidence_by_image p better fallible,
      show (Finset.univ.image editionSource).card = 2 by decide]
    norm_num [anchorConfidence, p, witnessAccuracy]
  have three : threeReportConfidence interviewLaw p = 27 / 28 := by
    change anchorConfidence 1 (protocolFactor interviewLaw p 3 (interview_support p fallible 3)) = _
    rw [interview_factor p fallible 3]
    norm_num [anchorConfidence, p, witnessAccuracy]
  exact ⟨full, two, three, by rw [full, three]; norm_num, by rw [two, three]; norm_num⟩

/-- A realizable experiment for the witness and for other symmetric calibrations. -/
noncomputable def independentAnchors (p : unitInterval) (better : 1 / 2 < p.val)
    (fallible : p.val < 1) : AnchorExperiment where
  original := interviewLaw p 3
  rival := interviewLaw (unitInterval.symm p) 3
  independentOriginal := (interviewLaw_spec p 3).2.1
  independentRival := (interviewLaw_spec (unitInterval.symm p) 3).2.1
  supported i := by
    rw [(interviewLaw_spec _ 3).2.2 i, unitInterval.coe_symm_eq]
    exact sub_pos.mpr fallible
  informative i := by
    rw [(interviewLaw_spec _ 3).2.2 i, (interviewLaw_spec p 3).2.2 i, unitInterval.coe_symm_eq]
    linarith

/-- Manuscript affinities, polarity-sensitive reconstruction, and bounds under differing source laws. -/
structure PluriformityAndRecovery : Prop where
  inventory : ∀ f : TextualAffinity, ∃ s : Scroll, citedAffinity s = f
  affinities : citedAffinity .jerB = .oldGreekVorlage ∧ citedAffinity .samuelA = .oldGreekVorlage ∧
    citedAffinity .isaiahA = .nonaligned ∧ distinctiveOrthography .isaiahA = true
  slotBijection : Function.Bijective Stream.slot
  obstruction : JeremiahObstruction
  likelihoodProduct : ∀ P : AnchorExperiment, pooledFactor P = ∏ i, singleFactor P i
  everySingle : ∀ (P : AnchorExperiment) (prior : ℝ), 0 < prior → ∀ s : Stream,
    anchorConfidence prior (singleFactor P s.slot) < anchorConfidence prior (pooledFactor P)
  copied : (∀ p : unitInterval, (literaryLaw p 3).real (allAffirm 3) = p.val) ∧ CopyComparison
  majorityMass : ∀ p : unitInterval,
    (interviewLaw p 3).real {ω | (ω 0 && ω 1) || (ω 0 && ω 2) || (ω 1 && ω 2)} = majorityAccuracy p.val
  majority : ∀ p : ℝ, 1 / 2 < p → p < 1 →
    majorityAccuracy p - p = p * (1 - p) * (2 * p - 1) ∧ p < majorityAccuracy p

/-- The recovery bounds depend on the source map and the conditional sampling laws. -/
theorem qumran_lxx_pluriformity_and_anchor_recovery : PluriformityAndRecovery := by
  refine ⟨?_, by decide, ?_, jeremiah_obstruction, fun P => register_factorization P Finset.univ,
    fun P prior hp s => (register_gain_iff P prior hp Finset.univ s.slot (Finset.mem_univ _)).2
      (by decide),
    ⟨copies_have_one_mass, copied_stream_bounds⟩, majority_measure_identity, majority_gain⟩
  · intro f
    cases f with
    | protoMasoretic => exact ⟨.jerA, rfl⟩
    | preSamaritan => exact ⟨.paleoExodusM, rfl⟩
    | oldGreekVorlage => exact ⟨.jerD, rfl⟩
    | nonaligned => exact ⟨.paleoLeviticusA, rfl⟩
  · unfold Function.Bijective Function.Injective Function.Surjective
    decide

#ddf_witness qumran_lxx_pluriformity_and_anchor_recovery :
    ¬ Laminar (catalogue jeremiahTable) ∧
    HasResolvedMarkedStemma (restrictedTable jeremiahRows {Stream.dss}) ∧
    (∀ flip, HasResolvedMarkedStemma (restrictedTable (repolarizedRows flip) ∅)) ∧
    threeReportConfidence literaryLaw witnessAccuracy = 3 / 4 ∧
    sourceConfidence witnessAccuracy editionSource = 9 / 10 ∧
    threeReportConfidence interviewLaw witnessAccuracy = 27 / 28 ∧
    threeReportConfidence literaryLaw witnessAccuracy < threeReportConfidence interviewLaw witnessAccuracy ∧
    sourceConfidence witnessAccuracy editionSource < threeReportConfidence interviewLaw witnessAccuracy ∧
    (interviewLaw witnessAccuracy 3).real {ω | (ω 0 && ω 1) || (ω 0 && ω 2) || (ω 1 && ω 2)} = 27 / 32 := by
  have texts := qumran_lxx_pluriformity_and_anchor_recovery
  obtain ⟨one, two, three, copiedLoss, sharedLoss⟩ := texts.copied.2
  refine ⟨texts.obstruction.nonlaminar, (texts.obstruction.price .dss).2,
    fun flip => (texts.obstruction.polarityFlip flip).2, one, two, three, copiedLoss, sharedLoss, ?_⟩
  rw [texts.majorityMass]
  norm_num [witnessAccuracy, majorityAccuracy]

/-! ## 3. The temple, local assemblies and resurrection hope

Josephus, Antiquities 13.297-298, contrasts inherited observances with written
requirements. Antiquities 18.11-25 distinguishes three schools and Judas's
Fourth Philosophy. It links Sadducees with elite status and reports their denial
of postmortem survival. Antiquities 20.199 identifies the high priest Ananus as
a Sadducee. These reports concern legal authority and a priestly office. The
sources give no inventory of a closed Sadducean biblical canon. Acts 23:6-8
contrasts Pharisaic and Sadducean positions on resurrection. Acts 24:14-15 gives
the Law, the Prophets and resurrection in Paul's own defense. Josephus, War
2.119-124,154-165, locates Essenes in multiple towns and describes immortal
souls. 1QS I.1-3 and VI.6-8 place instruction and regular study of scripture
within the community. 4Q521 fr. 2 col. ii line 12 speaks of reviving the dead.
A Qumran find does not settle every Essene's understanding of the body. Josephus
reports Pharisaic affinities for the Fourth Philosophy. Its relationship to
later Zealot factions and its autonomous teaching network remain open.

War 6.249-266 narrates the sanctuary fire in 70 CE. The Theodotos synagogue
inscription (Jerusalem, CIIP I.1, no. 9) attests public reading and instruction.
Mishnah Rosh Hashanah 4:1,3 later remembers post-destruction adaptations at
Yavneh and beyond. These sources motivate a model of the continuity of specified
practices. The model's site counts are parameters. The inscription does not
identify the site as Pharisaic, and a surviving practice does not establish an
unbroken institutional genealogy or the survival of every member. Deuteronomy
12:13-14 confines offerings to the chosen sanctuary. Compound loss models a
regional wartime disruption separately from the sanctuary fire. Only the
assemblies assigned to this compound depend on it. The extent of such dependence
among Essenes elsewhere is an open historical question.

See Josephus, [Antiquities XIII](https://penelope.uchicago.edu/Josephus/ant-13.html)
and [XVIII](https://penelope.uchicago.edu/Josephus/ant-18.html), [War II](https://penelope.uchicago.edu/Josephus/war-2.html)
and [VI](https://penelope.uchicago.edu/Josephus/war-6.html), the [Community Rule](https://www.imj.org.il/en/node/6594062),
the [transcription of 4Q521](https://library.biblicalarchaeology.org/sidebar/the-messiah-text-4q521-and-a-line-by-line-analysis/),
the [Theodotos inscription](https://image-database.nes.lsa.umich.edu/items/show/196),
[Deuteronomy 12](https://bible.usccb.org/bible/deuteronomy/12) and
[Mishnah Rosh Hashanah 4](https://www.sefaria.org/Mishnah_Rosh_Hashanah.4.1-9).
-/

/-- Movements distinguished by the sources on law, practice and postmortem hope. -/
inductive Movement where
  | pharisees | sadducees | essenesQumran | fourthPhilosophy
  deriving DecidableEq

/-- Shared observations of instruction, legal authority and hope, with separate codes
for direct resurrection teaching, a revival text, and indirect Pharisaic affinity. -/
inductive MovementFeature where
  | torah | prophets | ancestralObservances | writtenRequirements | communalRule
  | futureLife | affirmsResurrection | deniesResurrection | immortalSouls | revivalText
  | pharisaicAffinity | godAloneAsRuler
  deriving DecidableEq

/-- Positive evidence at the granularity of the cited sources. The Qumran comparison
includes the revival language of 4Q521 alongside Josephus's account of immortal souls. -/
def movementEvidence : Movement → Finset MovementFeature
  | .pharisees => {.torah, .prophets, .ancestralObservances, .futureLife, .affirmsResurrection}
  | .sadducees => {.torah, .writtenRequirements, .deniesResurrection}
  | .essenesQumran => {.torah, .prophets, .communalRule, .futureLife, .immortalSouls, .revivalText}
  | .fourthPhilosophy => {.pharisaicAffinity, .godAloneAsRuler}

/-- Direct affirmation or denial fixes the curriculum. A disputed or indirect attribution
leaves the teaching parameter open. -/
def teachesResurrection (m : Movement) (openHope : Bool) : Bool :=
  if .affirmsResurrection ∈ movementEvidence m then true
  else if .deniesResurrection ∈ movementEvidence m then false else openHope

/-- Host sites and institutional resources on which a site can depend. -/
inductive Venue where
  | temple | priestlyOffice | compound | assembly (district : ℕ)
  deriving DecidableEq

/-- Practices whose continuity can be tested independently. -/
inductive Practice where
  | sanctuaryOffering | scripturalReading | resurrectionTeaching
  deriving DecidableEq

/-- Candidate hosts, their direct prerequisites, and the practices permitted at each site.
A prerequisite can be an external resource. Only the sanctuary can host an offering. -/
structure CommunityNetwork where
  sites : Finset Venue
  prerequisites : Venue → Finset Venue
  practices : Venue → Finset Practice
  offeringSite : ∀ v, .sanctuaryOffering ∈ practices v → v = .temple

/-- Following zero or more prerequisite edges from a host to a required resource. -/
def CommunityNetwork.DependsOn (N : CommunityNetwork) : Venue → Venue → Prop :=
  Relation.ReflTransGen (fun v w => w ∈ N.prerequisites v)

/-- A host operates exactly when its entire prerequisite closure avoids the losses. -/
noncomputable def operationalSites (N : CommunityNetwork) (lost : Finset Venue) : Finset Venue := by
  classical
  exact N.sites.filter fun v => ∀ w ∈ lost, ¬ N.DependsOn v w

@[simp] private theorem mem_operationalSites {N : CommunityNetwork} {lost : Finset Venue} {v : Venue} :
    v ∈ operationalSites N lost ↔ v ∈ N.sites ∧ ∀ w ∈ lost, ¬ N.DependsOn v w := by
  classical
  simp [operationalSites]

/-- Number of operational hosts after the specified losses. -/
noncomputable def survival (N : CommunityNetwork) (lost : Finset Venue) : ℕ :=
  (operationalSites N lost).card

/-- A practice continues if an operational site can host it. -/
def hosts (N : CommunityNetwork) (lost : Finset Venue) (p : Practice) : Prop :=
  ∃ v ∈ operationalSites N lost, p ∈ N.practices v

/-- Every public host requires the temple, possibly through intermediate institutions. -/
def templeDependent (N : CommunityNetwork) : Prop :=
  ∀ v ∈ N.sites, N.DependsOn v .temple

/-- Losing any downstream resource disables a site that requires it through an intermediary. -/
theorem prerequisite_loss_cascades (N : CommunityNetwork) (lost : Finset Venue) {v via w : Venue}
    (first : via ∈ N.prerequisites v) (rest : N.DependsOn via w) (loss : w ∈ lost) :
    v ∉ operationalSites N lost :=
  fun live => (mem_operationalSites.mp live).2 w loss (.head first rest)

/-- Deuteronomy's central sanctuary condition eliminates offerings in every network after temple loss. -/
theorem temple_loss_ends_offerings (N : CommunityNetwork) (lost : Finset Venue) (h : .temple ∈ lost) :
    ¬ hosts N lost .sanctuaryOffering := by
  rintro ⟨v, live, offering⟩
  obtain rfl := N.offeringSite v offering
  exact (mem_operationalSites.mp live).2 _ h .refl

/-- Reading is always available at a study site. Resurrection instruction follows its curriculum. -/
def studyPractices (hope : Bool) : Finset Practice :=
  if hope then {.scripturalReading, .resurrectionTeaching} else {.scripturalReading}

private def venuePractices (hope : Bool) : Venue → Finset Practice
  | .temple => {.sanctuaryOffering}
  | _ => studyPractices hope

private theorem offering_site (hope : Bool) (v : Venue) :
    .sanctuaryOffering ∈ venuePractices hope v → v = .temple := by
  cases v <;> cases hope <;> simp [venuePractices, studyPractices]

/-- The sanctuary together with assemblies in the specified districts. -/
def venues (districts : Finset ℕ) : Finset Venue := insert .temple (districts.image Venue.assembly)

/-- District legal offices require the priestly office, which in turn requires the sanctuary.
The priestly office is an intermediate resource for these public hosts. -/
def templeOffice (districts : Finset ℕ) : CommunityNetwork where
  sites := venues districts
  prerequisites
    | .assembly _ => {.priestlyOffice}
    | .priestlyOffice => {.temple}
    | _ => ∅
  practices := venuePractices false
  offeringSite := offering_site false

/-- Local assemblies can teach independently after the loss of Jerusalem. -/
def studyNetwork (districts : Finset ℕ) (hope : Bool) : CommunityNetwork where
  sites := venues districts
  prerequisites _ := ∅
  practices := venuePractices hope
  offeringSite := offering_site hope

/-- A Judaean study cluster whose local groups rely on a common compound. -/
def compoundNetwork (districts : Finset ℕ) (hope : Bool) : CommunityNetwork where
  sites := insert .compound (districts.image Venue.assembly)
  prerequisites
    | .assembly _ => {.compound}
    | _ => ∅
  practices := venuePractices hope
  offeringSite := offering_site hope

/-- Possible Fourth Philosophy teaching networks. The parameter identifies exactly the districts
whose teaching requires Jerusalem. Josephus's report leaves both this set and the curriculum open. -/
def fourthNetwork (districts tied : Finset ℕ) (hope : Bool) : CommunityNetwork where
  sites := districts.image Venue.assembly
  prerequisites
    | .assembly i => if i ∈ tied then {.temple} else ∅
    | _ => ∅
  practices := venuePractices hope
  offeringSite := offering_site hope

/-- A realization of each movement's institutional model at the specified exposure and curriculum. -/
def movementNetwork (m : Movement) (districts tied : Finset ℕ) (openHope : Bool) : CommunityNetwork :=
  let hope := teachesResurrection m openHope
  match m with
  | .pharisees => studyNetwork districts hope
  | .sadducees => templeOffice districts
  | .essenesQumran => compoundNetwork districts hope
  | .fourthPhilosophy => fourthNetwork districts tied hope

private theorem single_hub_criterion (N : CommunityNetwork) :
    survival N {.temple} = 0 ↔ templeDependent N := by
  classical
  simp [survival, operationalSites, Finset.filter_eq_empty_iff, templeDependent]

private theorem independent_site (N : CommunityNetwork) {v : Venue} (h : N.prerequisites v = ∅)
    (w : Venue) : N.DependsOn v w ↔ w = v :=
  Relation.reflTransGen_iff_eq (fun x => by simp [h])

private theorem office_two_hop (sites : Finset ℕ) (i : ℕ) :
    .temple ∉ (templeOffice sites).prerequisites (.assembly i) ∧
      (templeOffice sites).DependsOn (.assembly i) .temple := by
  refine ⟨by simp [templeOffice], Relation.ReflTransGen.head (b := .priestlyOffice) ?_ (.single ?_)⟩ <;>
    simp [templeOffice]

private theorem office_depends (sites : Finset ℕ) : templeDependent (templeOffice sites) := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | outlying
  · exact .refl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp outlying
    exact (office_two_hop sites i).2

private theorem surviving_assemblies (sites outages : Finset ℕ) (hope : Bool) :
    operationalSites (studyNetwork sites hope) (venues outages) =
      (sites \ outages).image Venue.assembly := by
  ext v
  have reaches (w : Venue) : (studyNetwork sites hope).DependsOn v w ↔ w = v :=
    independent_site _ rfl w
  simp only [mem_operationalSites, reaches]
  cases v <;> simp [studyNetwork, venues]

private theorem study_capacity (sites outages : Finset ℕ) (hope : Bool) :
    survival (studyNetwork sites hope) (venues outages) = (sites \ outages).card := by
  rw [survival, surviving_assemblies, Finset.card_image_of_injective]
  exact fun _ _ eq => Venue.assembly.inj eq

private theorem reading_or_teaching (sites outages : Finset ℕ) (hope : Bool) (p : Practice) :
    hosts (studyNetwork sites hope) (venues outages) p ↔
      (sites \ outages).Nonempty ∧ p ∈ studyPractices hope := by
  unfold hosts
  rw [surviving_assemblies]
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨i, hi⟩, hp⟩
  · rintro ⟨⟨i, hi⟩, hp⟩
    exact ⟨.assembly i, Finset.mem_image_of_mem _ hi, hp⟩

private theorem compound_after_temple (sites : Finset ℕ) (hope : Bool) :
    operationalSites (compoundNetwork sites hope) {.temple} = insert .compound (sites.image Venue.assembly) := by
  ext v
  rw [mem_operationalSites]
  refine ⟨And.left, fun host => ⟨host, ?_⟩⟩
  intro w hw path
  obtain rfl := Finset.mem_singleton.mp hw
  rcases path.cases_tail with rfl | ⟨prev, _, lastEdge⟩
  · simp at host
  · cases prev <;> simp [compoundNetwork] at lastEdge

private theorem regional_loss (sites : Finset ℕ) (hope : Bool) :
    operationalSites (compoundNetwork sites hope) {.temple, .compound} = ∅ ∧
      operationalSites (studyNetwork sites true) {.temple, .compound} = sites.image Venue.assembly := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v live
    obtain ⟨host, avoids⟩ := mem_operationalSites.mp live
    apply avoids .compound (by simp)
    rcases Finset.mem_insert.mp host with rfl | localSite
    · exact .refl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp localSite
      exact .single (by simp [compoundNetwork])
  · ext v
    have reaches (w : Venue) : (studyNetwork sites true).DependsOn v w ↔ w = v :=
      independent_site _ rfl w
    simp only [mem_operationalSites, reaches]
    cases v <;> simp [studyNetwork, venues]

private theorem fourth_survivors (sites tied : Finset ℕ) (hope : Bool) :
    operationalSites (fourthNetwork sites tied hope) {.temple} = (sites \ tied).image Venue.assembly := by
  ext v
  cases v with
  | temple | priestlyOffice | compound => simp [fourthNetwork]
  | assembly i =>
    by_cases h : i ∈ tied
    · have reaches : (fourthNetwork sites tied hope).DependsOn (.assembly i) .temple :=
        .single (by simp [fourthNetwork, h])
      simp only [mem_operationalSites, Finset.mem_singleton, forall_eq, reaches]
      simp [fourthNetwork, h]
    · have reaches := independent_site (fourthNetwork sites tied hope) (v := .assembly i)
        (by simp [fourthNetwork, h]) .temple
      simp only [mem_operationalSites, Finset.mem_singleton, forall_eq, reaches]
      simp [fourthNetwork, h]

/-- Shared movement evidence and practice-specific continuity under sanctuary, district and compound loss. -/
structure TempleLossContinuity : Prop where
  torah : ∀ m ∈ ({.pharisees, .sadducees, .essenesQumran} : Finset Movement), .torah ∈ movementEvidence m
  prophetsAndHope : {MovementFeature.prophets, .futureLife} ⊆
    movementEvidence .pharisees ∩ movementEvidence .essenesQumran
  hubCriterion : ∀ N, survival N {.temple} = 0 ↔ templeDependent N
  offerings : ∀ N lost, .temple ∈ lost → ¬ hosts N lost .sanctuaryOffering
  sadduceanOffice : ∀ sites tied hope,
    survival (movementNetwork .sadducees sites tied hope) ∅ = sites.card + 1 ∧
    survival (movementNetwork .sadducees sites tied hope) {.temple} = 0
  compound : ∀ sites tied hope, operationalSites (movementNetwork .essenesQumran sites tied hope) {.temple} =
    insert .compound (sites.image Venue.assembly)
  regional : ∀ sites tied hope,
    operationalSites (movementNetwork .essenesQumran sites tied hope) {.temple, .compound} = ∅ ∧
    operationalSites (movementNetwork .pharisees sites tied hope) {.temple, .compound} = sites.image Venue.assembly
  fourthFamily : ∀ sites tied hope, operationalSites (movementNetwork .fourthPhilosophy sites tied hope) {.temple} =
    (sites \ tied).image Venue.assembly
  capacity : ∀ sites outages hope,
    survival (studyNetwork sites hope) (venues outages) = (sites \ outages).card
  continuity : ∀ sites outages hope,
    (hosts (studyNetwork sites hope) (venues outages) .scripturalReading ↔ (sites \ outages).Nonempty) ∧
    (hosts (studyNetwork sites hope) (venues outages) .resurrectionTeaching ↔ (sites \ outages).Nonempty ∧ hope = true)

/-- Exact capacity and practice bounds for the four institutional models. -/
theorem decentralized_synagogue_survives_single_point_catastrophe : TempleLossContinuity := by
  refine ⟨?_, by decide, single_hub_criterion, temple_loss_ends_offerings, ?_,
    fun sites _ hope => compound_after_temple sites hope,
    fun sites _ hope => regional_loss sites hope, fun sites tied hope => fourth_survivors sites tied hope,
    study_capacity, ?_⟩
  · intro m
    cases m <;> decide
  · intro sites tied hope
    refine ⟨?_, (single_hub_criterion _).2 (office_depends sites)⟩
    have distinct : Function.Injective Venue.assembly := fun _ _ h => Venue.assembly.inj h
    classical
    simp [movementNetwork, survival, operationalSites, templeOffice, venues,
      Finset.card_image_of_injective sites distinct]
  · intro sites outages hope
    cases hope <;> simp [reading_or_teaching, studyPractices]

/- The same districts and sanctuary loss distinguish all four models. A separate
compound loss tests regional exposure. An outlying office has only an indirect temple dependency. -/
#ddf_witness decentralized_synagogue_survives_single_point_catastrophe :
    let sites : Finset ℕ := {0, 1, 2}
    let N := fun m => movementNetwork m sites {1} true
    survival (N .pharisees) {.temple} = 3 ∧ survival (N .sadducees) {.temple} = 0 ∧
    survival (N .essenesQumran) {.temple} = 4 ∧ survival (N .fourthPhilosophy) {.temple} = 2 ∧
    operationalSites (N .essenesQumran) {.temple, .compound} = ∅ ∧
    operationalSites (N .pharisees) {.temple, .compound} = sites.image Venue.assembly ∧
    .temple ∉ (N .sadducees).prerequisites (.assembly 0) ∧ (N .sadducees).DependsOn (.assembly 0) .temple := by
  let sites : Finset ℕ := {0, 1, 2}
  let N := fun m => movementNetwork m sites {1} true
  have institutions := decentralized_synagogue_survives_single_point_catastrophe
  obtain ⟨cluster, localStudy⟩ := institutions.regional sites {1} true
  refine ⟨?_, (institutions.sadduceanOffice sites {1} true).2, ?_, ?_, cluster, localStudy, office_two_hop sites 0⟩
  · change survival (studyNetwork sites true) (venues ∅) = 3
    rw [institutions.capacity]
    decide
  · change (operationalSites (N .essenesQumran) {.temple}).card = 4
    rw [institutions.compound sites {1} true]
    decide
  · change (operationalSites (N .fourthPhilosophy) {.temple}).card = 2
    rw [institutions.fourthFamily sites {1} true]
    decide

/-! ## 4. Custody of witnesses after a site loss

A custody assignment is a counterfactual input. It places a copy of each source
at a reading site. Independent reports still require the two probability laws
above. The site count and the number of independent readable sources can differ.
-/

/-- Source slots held by surviving assemblies with an active reading practice. -/
noncomputable def readableSlots (N : CommunityNetwork) (lost : Finset Venue) (custody : Fin 3 → ℕ) :
    Finset (Fin 3) :=
  Finset.univ.filter fun i => Venue.assembly (custody i) ∈ operationalSites N lost ∧
    Practice.scripturalReading ∈ N.practices (.assembly (custody i))

/-- Readable source registers and the exact condition for gaining confidence from their agreement. -/
structure CustodyAfterLoss : Prop where
  hub : ∀ (N : CommunityNetwork) (custody : Fin 3 → ℕ), templeDependent N →
    readableSlots N {.temple} custody = ∅
  localRegister : ∀ sites outages hope custody,
    readableSlots (studyNetwork sites hope) (venues outages) custody =
      Finset.univ.filter (fun i => custody i ∈ sites \ outages)
  reconstruction : ∀ (P : AnchorExperiment) (prior : ℝ), 0 < prior →
    ∀ (N : CommunityNetwork) (lost : Finset Venue) (custody : Fin 3 → ℕ),
      let R := readableSlots N lost custody
      ∀ i ∈ R, anchorConfidence prior (singleFactor P i) <
        anchorConfidence prior (registerFactor P R) ↔ 1 < R.card

private theorem surviving_custody (institutions : TempleLossContinuity) : CustodyAfterLoss := by
  refine ⟨?_, ?_, fun P prior hp N lost custody =>
    register_gain_iff P prior hp (readableSlots N lost custody)⟩
  · intro N custody dependent
    have empty := Finset.card_eq_zero.mp ((institutions.hubCriterion N).2 dependent)
    simp [readableSlots, empty]
  · intro sites outages hope custody
    unfold readableSlots
    rw [surviving_assemblies]
    ext i
    cases hope <;> simp [studyNetwork, venuePractices, studyPractices]

/-- Worship, textual recovery, institutional continuity, and custody under explicit source assumptions. -/
theorem second_temple_historical_context_master :
    WorshipBoundary ∧ PluriformityAndRecovery ∧ TempleLossContinuity ∧ CustodyAfterLoss := by
  have institutions := decentralized_synagogue_survives_single_point_catastrophe
  exact ⟨second_temple_worship_boundary_separates_profiles,
    qumran_lxx_pluriformity_and_anchor_recovery, institutions, surviving_custody institutions⟩

/- Each stream is hosted in its own district before the loss. The two smaller registers
come from losing district 1 and from losing the temple on the office topology. -/
#ddf_witness second_temple_historical_context_master :
    let sites : Finset ℕ := {0, 1, 2}
    let study := studyNetwork sites true
    let office := templeOffice sites
    let custody := fun i : Fin 3 => i.val
    let allThree := readableSlots study {.temple} custody
    let remainingTwo := readableSlots study (venues {1}) custody
    ∃ P : AnchorExperiment,
      allThree = Finset.univ ∧ remainingTwo = {0, 2} ∧
      survival study {.temple} = 3 ∧ survival study (venues {1}) = 2 ∧
      (∀ s : Stream, anchorConfidence 1 (singleFactor P s.slot) = 3 / 4) ∧
      anchorConfidence 1 (registerFactor P allThree) = 27 / 28 ∧
      3 / 4 < anchorConfidence 1 (registerFactor P allThree) ∧
      anchorConfidence 1 (registerFactor P remainingTwo) = 9 / 10 ∧
      3 / 4 < anchorConfidence 1 (registerFactor P remainingTwo) ∧
      hosts study (venues {1}) .scripturalReading ∧ hosts study (venues {1}) .resurrectionTeaching ∧
      survival office {.temple} = 0 ∧ readableSlots office {.temple} custody = ∅ := by
  obtain ⟨_, _, institutions, records⟩ := second_temple_historical_context_master
  let sites : Finset ℕ := {0, 1, 2}
  let custody := fun i : Fin 3 => i.val
  let P := independentAnchors witnessAccuracy (by norm_num [witnessAccuracy]) (by norm_num [witnessAccuracy])
  have factors (i : Fin 3) : singleFactor P i = 3 := by
    change (interviewLaw witnessAccuracy 3).real (affirms i) /
      (interviewLaw (unitInterval.symm witnessAccuracy) 3).real (affirms i) = 3
    rw [(interviewLaw_spec witnessAccuracy 3).2.2 i, (interviewLaw_spec (unitInterval.symm witnessAccuracy) 3).2.2 i]
    norm_num [witnessAccuracy]
  have templeOnly : venues ∅ = {.temple} := by simp [venues]
  have allThree : readableSlots (studyNetwork sites true) {.temple} custody = Finset.univ := by
    rw [← templeOnly, records.localRegister]
    decide
  have remainingTwo : readableSlots (studyNetwork sites true) (venues {1}) custody = {0, 2} := by
    rw [records.localRegister]
    decide
  have three : anchorConfidence 1 (registerFactor P
      (readableSlots (studyNetwork sites true) {.temple} custody)) = 27 / 28 := by
    rw [allThree, register_factorization]
    norm_num [anchorConfidence, Fin.prod_univ_three, factors]
  have two : anchorConfidence 1 (registerFactor P
      (readableSlots (studyNetwork sites true) (venues {1}) custody)) = 9 / 10 := by
    rw [remainingTwo, register_factorization]
    norm_num [anchorConfidence, factors]
  have practices := institutions.continuity sites {1} true
  have kept : (sites \ {1}).Nonempty := ⟨0, by decide⟩
  refine ⟨P, allThree, remainingTwo, ?_, ?_, ?_, three, ?_, two, ?_, practices.1.mpr kept,
    practices.2.mpr ⟨kept, rfl⟩, (institutions.sadduceanOffice sites ∅ false).2,
    records.hub _ custody (office_depends sites)⟩
  · rw [← templeOnly, institutions.capacity]
    decide
  · rw [institutions.capacity]
    decide
  · intro s
    norm_num [anchorConfidence, factors]
  · rw [three]
    norm_num
  · rw [two]
    norm_num

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "H-6"
  master := some ``second_temple_historical_context_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
}

open Lean DDF.Meta.KernelHygieneAndVacuityAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  let checkedEnv := Environment.ofKernelEnv env.toKernelEnv
  for (name, info) in env.constants.map₂.toList do
    if let .thmInfo _ := info then
      if isPrivateName name && !(privateToUserName name).isInternalDetail then
        withEnv checkedEnv (checkNonVacuousDecl name)

end DDF.History.SecondTempleJudaismMonotheismAndApocalypticContext




