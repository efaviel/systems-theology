import DDF.Sources.EmpiricalMultiStudyPools
import DDF.Sources.EmpiricalExtended
import DDF.UnifiedReality.HingesAndCalibration.EpistemicTierSeparationAndSynkatabasisBoundary

/-!
# Shared divine names, exile resilience and bereavement reports

The lexical result concerns relations on a common vocabulary. The exile check
compares rules against a stipulated sequence of shocks. The survey calibration
uses published point estimates and varies the unmeasured verification and
selection parameters over their full admissible ranges.
-/

namespace DDF.UnifiedReality.HingesAndCalibration.SharedLexiconExileFilterAndBereavementCalibration

open DDF.UnifiedReality.HingesAndCalibration.EpistemicTierSeparationAndSynkatabasisBoundary
  (FormalAnchorTier FormalClaim)
open DDF.Sources

universe u

/-! ## Pure theorem on a shared surface vocabulary -/

abbrev Lex := Fin 4
abbrev el : Lex := 0
abbrev elohim : Lex := 1
abbrev adonai : Lex := 2
abbrev logos : Lex := 3

def sharedVocabulary : Finset Lex := {el, elohim, adonai, logos}

/-- A center names the referent of a token in this reading. Creation and
consort relations hold between referents. -/
structure RelationalTheology where
  center : Lex → Lex
  creates : Lex → Lex → Prop
  consort : Lex → Lex → Prop

def RelationalTheology.rel (m : RelationalTheology) (x y : Lex) : Prop :=
  m.creates (m.center x) (m.center y) ∨ m.consort (m.center x) (m.center y)

def RelationalTheology.UncreatedCenter (m : RelationalTheology) (c : Lex) : Prop :=
  (∃ x, m.center x = c) ∧ ∀ x, ¬ m.creates (m.center x) c

/-- El names the covenant Creator, YHWH. Adonai and Logos share that center.
Elohim here supplies the plural council use of the word, giving the relation
a creaturely target. Each assignment is a reading of these four tokens. -/
def covenantCreatorStruct : RelationalTheology where
  center x := if x = elohim then elohim else el
  creates x y := x = el ∧ y = elohim
  consort _ _ := False

/-- The same two centers are uncreated and paired as peers in the council. -/
def pantheonCouncilStruct : RelationalTheology where
  center := covenantCreatorStruct.center
  creates _ _ := False
  consort x y := (x = el ∧ y = elohim) ∨ (x = elohim ∧ y = el)

/-- Logos now has a distinct center and receives its existence from El. -/
def subordinateIntermediaryStruct : RelationalTheology where
  center x := if x = logos then logos else covenantCreatorStruct.center x
  creates x y := x = el ∧ (y = elohim ∨ y = logos)
  consort _ _ := False

def semanticCenterProfiles : Prop :=
  let c := covenantCreatorStruct
  let p := pantheonCouncilStruct
  let s := subordinateIntermediaryStruct
  (∀ root, c.UncreatedCenter root ↔ root = el) ∧
  c.center logos = c.center el ∧ (∀ x, ¬ c.consort el x) ∧
  c.rel el elohim ∧ (∀ x y, c.rel x y → ¬ c.rel y x) ∧
  p.UncreatedCenter el ∧ p.UncreatedCenter elohim ∧
  p.consort el elohim ∧ (∀ x y, p.rel x y ↔ p.rel y x) ∧
  s.creates (s.center el) (s.center logos) ∧ ¬ s.rel logos el

/-- On every inhabited vocabulary, every binary relation has a non-isomorphic
alternative on exactly the same tokens. A token witnesses inhabitation. -/
def alternativeOnSameVocabulary (α : Type u) : FormalClaim α (α → α → Prop) :=
  fun _ r => ∃ s : α → α → Prop, IsEmpty (RelIso r s)

theorem shared_lexicon_non_isomorphic_semantic_center :
    (∀ α : Type u, FormalAnchorTier.pureTheorem.Realizes (alternativeOnSameVocabulary α)) ∧
    sharedVocabulary = Finset.univ ∧ sharedVocabulary.card = 4 ∧ semanticCenterProfiles ∧
    IsEmpty (RelIso covenantCreatorStruct.rel pantheonCouncilStruct.rel) ∧
    IsEmpty (RelIso covenantCreatorStruct.rel subordinateIntermediaryStruct.rel) := by
  have onlyTarget : ∀ x y, covenantCreatorStruct.rel x y → y = elohim := by
    unfold RelationalTheology.rel covenantCreatorStruct
    decide
  -- An isomorphism would pull two distinct targets back to the sole covenant target.
  have excludes {r : Lex → Lex → Prop} {a b c d : Lex}
      (hab : r a b) (hcd : r c d) (hne : b ≠ d) : IsEmpty (RelIso covenantCreatorStruct.rel r) := by
    refine ⟨fun e => hne (e.symm.injective ?_)⟩
    exact (onlyTarget _ _ (e.symm.map_rel_iff.mpr hab)).trans
      (onlyTarget _ _ (e.symm.map_rel_iff.mpr hcd)).symm
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro α token r
    by_cases loop : ∃ x, r x x
    · obtain ⟨x, hx⟩ := loop
      exact ⟨fun _ _ => False, ⟨fun e => e.map_rel_iff.mpr hx⟩⟩
    · exact ⟨Eq, ⟨fun e => loop ⟨token, e.map_rel_iff.mp rfl⟩⟩⟩
  · unfold semanticCenterProfiles RelationalTheology.UncreatedCenter RelationalTheology.rel
    unfold pantheonCouncilStruct subordinateIntermediaryStruct covenantCreatorStruct
    decide
  · apply excludes (a := el) (b := elohim) (c := elohim) (d := el)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · decide
  · apply excludes (a := el) (b := elohim) (c := el) (d := logos)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · decide

/-! ## Stylized model check across the three exile shocks -/

inductive ExileShock where
  | northernCollapse       -- 722/721 BCE, Jerusalem's temple still stands
  | jerusalemDestruction   -- 587/586 BCE, Jerusalem and its temple fall
  | persianReturn          -- 539/538 BCE, return begins before the temple is rebuilt
  deriving DecidableEq

def exileSequence : List ExileShock := [.northernCollapse, .jerusalemDestruction, .persianReturn]

def ExileShock.templeStanding : ExileShock → Bool
  | .northernCollapse => true
  | .jerusalemDestruction | .persianReturn => false

/-- The model stipulates outstanding covenant breach at the two collapses
and release from judgment at the return. -/
def ExileShock.outstandingBreach : ExileShock → Bool
  | .northernCollapse | .jerusalemDestruction => true
  | .persianReturn => false

structure ExileOutcome where
  nationalDefeat : Bool
  sovereigntyConfessed : Bool
  worshipContinues : Bool
  deriving DecidableEq

/-- The last two fields record continued confession and worship in the community. -/
def ExileShock.observed : ExileShock → ExileOutcome
  | .northernCollapse | .jerusalemDestruction => ⟨true, true, true⟩
  | .persianReturn => ⟨false, true, true⟩

/-- The pre-exilic lawsuit rule takes a covenant condition as its sole input.
It forecasts defeat under breach and permits worship throughout exile. -/
def covenantLawsuitForecast (outstandingBreach : Bool) : ExileOutcome :=
  ⟨outstandingBreach, true, true⟩

def territorialFit (shock : ExileShock) (o : ExileOutcome) : Prop :=
  o.sovereigntyConfessed = shock.templeStanding ∧ o.worshipContinues = shock.templeStanding

inductive ExileModel where
  | territorialPatron
  | universalCreatorCovenant
  | unconstrainedAdHocExcuse (revision : ExileShock → Option ExileOutcome)

def ExileModel.Fits (m : ExileModel) (shock : ExileShock) (o : ExileOutcome) : Prop :=
  match m with
  | .territorialPatron => territorialFit shock o
  | .universalCreatorCovenant => o = covenantLawsuitForecast shock.outstandingBreach
  | .unconstrainedAdHocExcuse revision =>
    match revision shock with
    | none => territorialFit shock o
    | some revised => o = revised

def survivesShocks : FormalClaim (List ExileShock) ExileModel :=
  fun shocks m => ∀ shock ∈ shocks, m.Fits shock shock.observed

/-- As in the 70 CE synagogue model (K.HIS.041), loss of a sanctuary tests
which commitments depend on it. An unrestricted retrospective revision can
fit every possible sequence of outcomes, including the recorded one. -/
theorem ane_exile_filter_territorial_vs_universal_creator :
    FormalAnchorTier.modelCheck.Realizes survivesShocks ∧
    ExileModel.territorialPatron.Fits .northernCollapse ExileShock.northernCollapse.observed ∧
    ¬ ExileModel.territorialPatron.Fits .jerusalemDestruction ExileShock.jerusalemDestruction.observed ∧
    (∀ e, ∃! o, ExileModel.universalCreatorCovenant.Fits e o) ∧
    survivesShocks exileSequence .universalCreatorCovenant ∧
    survivesShocks exileSequence (.unconstrainedAdHocExcuse (fun e => some e.observed)) ∧
    (∀ possible : ExileShock → ExileOutcome, ∃ revision : ExileShock → Option ExileOutcome,
      ∀ e, (ExileModel.unconstrainedAdHocExcuse revision).Fits e (possible e)) ∧
    ¬ (∀ m, survivesShocks exileSequence m → m = .universalCreatorCovenant) := by
  have loss : ¬ territorialFit .jerusalemDestruction ExileShock.jerusalemDestruction.observed :=
    fun h => Bool.noConfusion h.1
  have covenant : survivesShocks exileSequence .universalCreatorCovenant := by
    intro shock _
    cases shock <;> rfl
  have rescue : survivesShocks exileSequence (.unconstrainedAdHocExcuse (fun e => some e.observed)) :=
    fun _ _ => rfl
  exact ⟨⟨exileSequence, .universalCreatorCovenant, .territorialPatron, covenant,
      fun h => loss (h .jerusalemDestruction (by decide))⟩,
    ⟨rfl, rfl⟩, loss, fun e => ⟨covenantLawsuitForecast e.outstandingBreach, rfl, fun _ h => h⟩,
    covenant, rescue, fun possible => ⟨fun e => some (possible e), fun _ => rfl⟩,
    fun unique => ExileModel.noConfusion (unique _ rescue)⟩

/-! ## Empirical calibration and the range under unknown verification -/

private def studyPoint (sources : List SourceRecord) (sid label : String) : Option ℚ :=
  (lookupBoundIn sources sid label).bind RationalInterval.point

structure ReesSurvey where
  interviewed : ℚ
  anyExperience : ℚ
  tactile : ℚ
  nondisclosure : ℚ
  deriving DecidableEq

def registeredRees : Option ReesSurvey := do
  let point := studyPoint empiricalExtendedSources "SRC.EMPX.REES.WIDOWHOOD.1971"
  return ⟨← point "rees_1971_interviewed_cohort_n", ← point "rees_1971_any_hallucination_or_illusion_prop",
    ← point "rees_1971_tactile_hallucination_prop", ← point "rees_1971_never_previously_disclosed_prop"⟩

/-- Rees interviewed a defined widowed population. Among the 137 reporting an
experience, 38 had previously disclosed it (Rees, p. 40). The remaining 99/137
give the unique integer count consistent with the registered 72.3 percent. -/
def ReesSurvey.Calibrated (d : ReesSurvey) : Prop :=
  let reporters := d.interviewed * d.anyExperience
  d.interviewed = 293 ∧ reporters = 137 ∧ d.tactile = 8 / 293 ∧ d.tactile < 3 / 100 ∧
  d.nondisclosure = 723 / 1000 ∧
  (∀ k : Fin 138, |(k.val : ℚ) / reporters - d.nondisclosure| ≤ 1 / 2000 ↔ k.val = 99) ∧
  7 / 10 < 99 / reporters

private theorem rees_registered_calibration :
    ∃ d, registeredRees = some d ∧ d.Calibrated := by
  refine ⟨⟨293, 137 / 293, 8 / 293, 723 / 1000⟩, by decide +kernel, ?_⟩
  unfold ReesSurvey.Calibrated
  decide +kernel

structure ElsaesserSurvey where
  responses : ℚ
  viable : ℚ
  notAlone : ℚ
  companionGivenNotAlone : ℚ
  deriving DecidableEq

def registeredElsaesser : Option ElsaesserSurvey := do
  let point := studyPoint empiricalMultiStudySources "SRC.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021"
  return ⟨← point "elsaesser_total_responses", ← point "elsaesser_viable_responses",
    ← point "elsaesser_not_alone_share", ← point "elsaesser_companion_witness_given_not_alone"⟩

/-- Joint share at the precision of the two published percentages. -/
def ElsaesserSurvey.reportedShare (d : ElsaesserSurvey) : ℚ :=
  d.notAlone * d.companionGivenNotAlone

/-- Changing verification and selection assumptions leaves the reported share fixed. -/
def companionReportClaim : FormalClaim ElsaesserSurvey (ℝ × ℝ) :=
  fun d _ => 7 / 100 < d.reportedShare

/-- Population rate under the stipulated independent-verification fraction
`v` and purposive selection inflation `s`. -/
noncomputable def verifiedRate (reported v s : ℝ) : ℝ := reported * v / s

/-- Every real rate in the interval is attained, including both endpoints. -/
private theorem verified_rate_range {reported : ℝ} (hr : 0 < reported) (rate : ℝ) :
    (∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ s ≥ (1 : ℝ), verifiedRate reported v s = rate) ↔
      rate ∈ Set.Icc 0 reported := by
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    have product := mul_nonneg hr.le hv.1
    exact ⟨div_nonneg product (zero_le_one.trans hs),
      (div_le_self product hs).trans (mul_le_of_le_one_right hr.le hv.2)⟩
  · intro h
    refine ⟨rate / reported, ⟨div_nonneg h.1 hr.le, (div_le_one₀ hr).mpr h.2⟩, 1, le_rfl, ?_⟩
    exact (div_one _).trans (mul_div_cancel₀ rate hr.ne')

def ElsaesserSurvey.Calibrated (d : ElsaesserSurvey) : Prop :=
  d.responses = 1004 ∧ d.viable = 991 ∧ d.notAlone = 364 / 1000 ∧
  d.companionGivenNotAlone = 210 / 1000 ∧ d.reportedShare = 7644 / 100000 ∧
  7 / 100 < d.reportedShare ∧
  ∀ rate : ℝ, (∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ s ≥ (1 : ℝ),
    verifiedRate d.reportedShare v s = rate) ↔ rate ∈ Set.Icc 0 (d.reportedShare : ℝ)

/-- A zero companion-report share contradicts the self-selected survey.
Independent companion testimony and the population selection factor remain
unmeasured, so zero belongs to the interval for the verified rate. -/
theorem rees1971_vs_elsaesser2021_bereavement_calibration :
    FormalAnchorTier.empiricalCalibration.Realizes companionReportClaim ∧
    (∃ d, registeredRees = some d ∧ d.Calibrated) ∧
    (∃ d, registeredElsaesser = some d ∧ d.Calibrated) := by
  let survey : ElsaesserSurvey := ⟨1004, 991, 364 / 1000, 210 / 1000⟩
  have registered : registeredElsaesser = some survey := by decide +kernel
  have reported : (7 / 100 : ℚ) < survey.reportedShare := by decide +kernel
  have positive : (0 : ℚ) < survey.reportedShare := lt_trans (by norm_num) reported
  refine ⟨⟨fun _ _ _ => Iff.rfl, survey, {survey with companionGivenNotAlone := 0},
      (0, 1), reported, ?_⟩, rees_registered_calibration, survey, registered,
    rfl, rfl, rfl, rfl, by decide +kernel, reported, verified_rate_range (by exact_mod_cast positive)⟩
  change ¬ (7 / 100 : ℚ) < survey.notAlone * 0
  norm_num

theorem shared_lexicon_exile_filter_and_bereavement_master :
    (type_of% shared_lexicon_non_isomorphic_semantic_center.{u}) ∧
    (type_of% ane_exile_filter_territorial_vs_universal_creator) ∧
    (type_of% rees1971_vs_elsaesser2021_bereavement_calibration) :=
  ⟨shared_lexicon_non_isomorphic_semantic_center, ane_exile_filter_territorial_vs_universal_creator,
    rees1971_vs_elsaesser2021_bereavement_calibration⟩

end DDF.UnifiedReality.HingesAndCalibration.SharedLexiconExileFilterAndBereavementCalibration
