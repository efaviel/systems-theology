import DDF.Sources.Schema
import DDF.Sources.EmpiricalMultiStudyPools
import DDF.Sources.EmpiricalHingeCalibrationTables
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

/-!
# Multi-study calibration

Each entry keeps the source's scale, denominator and outcome direction. The live
audit checks each materialized interval once. The comparisons below then use
only rational constants and the previously calibrated hinge inputs.
-/

namespace DDF.Kernel.MultiStudyMetaCalibration

open DDF.Sources
open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev NumericalBound := RationalInterval

def lookupMultiStudyBound (sid label : String) : Option NumericalBound := do
  let src ← empiricalMultiStudySources.find? (fun s => s.id == sid)
  let .empirical e := src.payload | none
  (e.quantitativeBounds.find? (fun entry => entry.1 == label)).map Prod.snd

/-- A populated interval on the scale of the source, including its reference point. -/
structure Estimate where
  lower : Rat
  point : Rat
  upper : Rat
  deriving DecidableEq

private def exactValue (v : Rat) : Estimate := ⟨v, v, v⟩

def Estimate.endpoints (e : Estimate) : Rat × Rat := (e.lower, e.upper)

namespace Measures

/-! ## Corpus counts and overlap -/

def dssWords : Rat := 500995
def baraTargets : Rat := 53
def baraNearMalak : Rat := 0
def avadTargets : Rat := 94
def avadNearMalak : Rat := 0

def samaritanWords : Rat := 114891

def fathersTokens : Rat := 63220
def withinIgnatius : Rat := 73 / 9872
def twoWays : Rat := 133 / 2136
def excludingTwoWays : Rat := 82 / 35239
def fathersVsSblgnt : Rat := 1099 / 61777
def ignatiusVsSblgnt : Rat := 85 / 7708

def markWitnesses : Rat := 284
def vaticanus : Rat := 59 / 74
def sinaiticus : Rat := 21 / 29
def majorityText : Rat := 65 / 141
def papyrus45 : Rat := 6 / 19

def iesous : Rat := 607 / 607
def christos : Rat := 329 / 329

def mtLikeShare : Rat := 55 / 121

def synopticBothShare : Rat := 1938 / 11078

def transcribedPages : Rat := 56315 / 2149278

def splitGuidingLines : Rat := 106

def radiocarbonDates : Rat := 27

def amuletLines : Rat := 18

def posAgreement : Rat := 9464 / 10000

def tengyurPositions : Rat := 3461

/-! ## Trauma, flourishing and restorative outcomes -/

def wmhRespondents : Rat := 68894
def traumaExposure : Rat := 704 / 1000

def ptsdGivenTrauma : Rat := 56 / 1000

def remissionParticipants : Rat := 81642
def remission : Estimate := ⟨80 / 1000, 440 / 1000, 890 / 1000⟩

def generalRecidivism : Estimate := ⟨72 / 100, 83 / 100, 95 / 100⟩
def violentRecidivism : Estimate := ⟨56 / 100, 88 / 100, 138 / 100⟩
def victimSatisfaction : Estimate := ⟨39 / 100, 64 / 100, 88 / 100⟩

def reachUnforgiveness : Estimate := ⟨-58 / 100, -53 / 100, -47 / 100⟩

def groupProcess : Estimate := ⟨43 / 100, 82 / 100, 121 / 100⟩
def individualProcess : Estimate := ⟨68 / 100, 166 / 100, 264 / 100⟩
def decisionOnly : Estimate := ⟨-24 / 100, -4 / 100, 16 / 100⟩

def flourishingRespondents : Rat := 128868
def flourishingCountries : Rat := 22
def flourishingModelOne : Estimate := ⟨-25 / 100, -22 / 100, -18 / 100⟩
def flourishingModelTwo : Estimate := ⟨-4 / 100, -3 / 100, -2 / 100⟩

/-! ## Offending, habit and social context -/

def swedishPersistence : Rat := 10 / 1000

def chronicAt50 : Rat := 28 / 409
def persistentAt61 : Rat := 54 / 392

def rearrestOne : Rat := 368 / 1000
def rearrestThree : Rat := 615 / 1000
def rearrestFive : Rat := 708 / 1000

def gymMonths : Estimate := ⟨4, 4, 7⟩
def hospitalShifts : Estimate := ⟨9, 9, 10⟩

def habitMedian : Estimate := ⟨59, 59, 66⟩
def habitMean : Estimate := ⟨106, 106, 154⟩
def habitIndividual : Estimate := ⟨4, 4, 335⟩

def isolationAdjustedHazard : Estimate := ⟨120 / 100, 126 / 100, 133 / 100⟩

def landTradeoffRefusal : Rat := 46 / 100

/-! ## Ecology, extinction and nociception -/

def depositAgeMa : Rat := 512
def brachiopods : Rat := 429
def biomassDifference : Rat := -2608 / 10000

def parasitismSamples : Rat := 373
def fossilSpecimens : Rat := 99232
def paleozoicMedian : Rat := 5 / 100
def mesozoicMedian : Rat := 4 / 100
def cenozoicMedian : Rat := 10 / 100

def pbdbCollections : Rat := 124605
def ordovicianLoss : Estimate := ⟨44, 53, 61⟩
def devonianLoss : Estimate := ⟨38, 50, 61⟩
def permianLoss : Estimate := ⟨67, 75, 82⟩
def triassicLoss : Estimate := ⟨53, 60, 68⟩
def cretaceousLoss : Estimate := ⟨33, 42, 51⟩

def stratigraphicRanges : Rat := 116060

def metazoaAgeMa : Estimate := ⟨5934 / 10, 5934 / 10, 6132 / 10⟩

def troutAcid : Rat := 53 / 100
def troutAcidMorphine : Rat := 2 / 100
def crabShock : Rat := 14 / 55
def crabControl : Rat := 0 / 49
def beeUnheated : Rat := 50 / 100
def beeHeated : Rat := 30 / 100

def dutchFlocks : Rat := 113380
def norwegianBirds : Rat := 420300
def severeLesionsRR : Estimate := ⟨31 / 10, 58 / 10, 107 / 10⟩

def wildTerrestrialBiomass : Estimate := ⟨13, 20, 38⟩

/-! ## Cosmology and demography -/

def actTau : Estimate := ⟨6532 / 100, 6611 / 100, 6690 / 100⟩
def planckAct : Estimate := ⟨6712 / 100, 6762 / 100, 6812 / 100⟩
def actDesiDr1 : Estimate := ⟨6786 / 100, 6822 / 100, 6858 / 100⟩
def actDesiDr2 : Estimate := ⟨6816 / 100, 6843 / 100, 6870 / 100⟩

def sptD1 : Estimate := ⟨6606 / 100, 6666 / 100, 6726 / 100⟩
def sptActPlanck : Estimate := ⟨6681 / 100, 6719 / 100, 6757 / 100⟩

def lensesAlone : Estimate := ⟨693 / 10, 737 / 10, 784 / 10⟩
def lensesPantheon : Estimate := ⟨683 / 10, 716 / 10, 755 / 10⟩
def lensesPantheonSlacs : Estimate := ⟨706 / 10, 743 / 10, 774 / 10⟩

def chsh : Estimate := ⟨20714 / 10000, 20747 / 10000, 20780 / 10000⟩

def pewGeographies : Rat := 201
def christianShare : Rat := 288 / 1000
def muslimShare : Rat := 256 / 1000
def unaffiliatedShare : Rat := 242 / 1000
def chinaShareOfUnaffiliated : Rat := 671 / 1000

def wvsRespondents : Rat := 97220
def jointRespondents : Rat := 156658
def wvsNoGod : Rat := 191 / 1000
def wvsAtheist : Rat := 89 / 1000

def philosophersAtheism : Rat := 1185 / 1770
def philosophersTheism : Rat := 335 / 1770
def indirectDisbelief : Estimate := ⟨13 / 100, 26 / 100, 39 / 100⟩
def directDisbelief : Estimate := ⟨14 / 100, 17 / 100, 21 / 100⟩
def impossibleItem : Estimate := ⟨198 / 1000, 340 / 1000, 477 / 1000⟩

/-! ## Safeguarding, covert responses and replicability -/

def csaMetaParticipants : Rat := 9911748

def usAccused : Rat := 40 / 1000
def germanAccused : Rat := 44 / 1000
def australianRaw : Rat := 507 / 9025
def australianWeighted : Rat := 70 / 1000
def staticParticipants : Rat := 71515
def staticAuc : Estimate := ⟨671 / 1000, 689 / 1000, 706 / 1000⟩

def claassenCmd : Rat := 16 / 104
def recoveryOR : Estimate := ⟨12 / 10, 46 / 10, 171 / 10⟩
def montiCmd : Rat := 5 / 54

def affirmationIncrease : Rat := 49 / 100
def preRlFaking : Estimate := ⟨102 / 1000, 119 / 1000, 136 / 1000⟩
def postRlFaking : Estimate := ⟨753 / 1000, 784 / 1000, 815 / 1000⟩

def samePattern : Estimate := ⟨492 / 1000, 151 / 274, 609 / 1000⟩
def definitions : Rat := 13
def definitionSpan : Estimate := ⟨286 / 1000, 151 / 274, 748 / 1000⟩
def threeOfFive : Rat := 51 / 112

def undernourishment : Estimate := ⟨74 / 1000, 78 / 1000, 85 / 1000⟩

end Measures

open Measures

/-- Source keys are shared by the query audit and the materialization certificate. -/
private def studyTables : List (String × List (String × Estimate)) :=
  [("SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY",
      [("dss_total_words", exactValue dssWords),
       ("dss_nonbiblical_extant_bara_count", exactValue baraTargets),
       ("dss_nonbiblical_extant_bara_near_malak_6w", exactValue baraNearMalak),
       ("dss_nonbiblical_extant_avad_count", exactValue avadTargets),
       ("dss_nonbiblical_extant_avad_near_malak_6w", exactValue avadNearMalak)]),
   ("SRC.EMPM.DTUCPH.SAMARITAN_PENTATEUCH",
      [("sp_total_word_nodes", exactValue samaritanWords)]),
   ("SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS",
      [("af_total_normalized_tokens", exactValue fathersTokens),
       ("af_within_ignatius_21pairs_4gram_rate", exactValue withinIgnatius),
       ("af_didache_barnabas_two_ways_4gram_rate", exactValue twoWays),
       ("af_cross_author_excl_two_ways_4gram_rate", exactValue excludingTwoWays),
       ("af_all15_vs_sblgnt_4gram_rate", exactValue fathersVsSblgnt),
       ("af_ignatius7_vs_sblgnt_4gram_rate", exactValue ignatiusVsSblgnt)]),
   ("SRC.EMPM.COMPTC.MARK_284_WITNESSES",
      [("mark_collation_witnesses_n", exactValue markWitnesses),
       ("mark_03_vaticanus_vs_ausgangstext_ubs5", exactValue vaticanus),
       ("mark_01_sinaiticus_vs_ausgangstext_ubs5", exactValue sinaiticus),
       ("mark_majority_text_vs_ausgangstext_ubs5", exactValue majorityText),
       ("mark_p45_vs_ausgangstext_ubs5_extant19", exactValue papyrus45)]),
   ("SRC.EMPM.PARK.NOMINA_SACRA.2025",
      [("iesous_contraction_share", exactValue iesous),
       ("christos_contraction_share", exactValue christos)]),
   ("SRC.EMPM.TOV.QUMRAN_CENSUS.2012",
      [("mt_like_share", exactValue mtLikeShare)]),
   ("SRC.EMPM.ABAKUKS.SYNOPTIC.2012",
      [("both_share", exactValue synopticBothShare)]),
   ("SRC.EMPM.WERNER.NTVMR_COVERAGE.2024",
      [("all_pages_transcribed_share", exactValue transcribedPages)]),
   ("SRC.EMPM.ECM_REVELATION.2024",
      [("split_guiding_lines_n", exactValue splitGuidingLines)]),
   ("SRC.EMPM.POPOVIC.DSS_RADIOCARBON.2025",
      [("valid_radiocarbon_dates_n", exactValue radiocarbonDates)]),
   ("SRC.EMPM.FRANKFURT.SILVER_AMULET.2024",
      [("inscription_lines_n", exactValue amuletLines)]),
   ("SRC.EMPM.FAQIH.QAMAR_QURAN.2026",
      [("qac_qamar_pos_agreement", exactValue posAgreement)]),
   ("SRC.EMPM.TOHOKU.DERGE_TIBETAN.2026",
      [("tengyur_positions_n", exactValue tengyurPositions)]),
   ("SRC.EMPM.KESSLER.WMH_TRAUMA.2017",
      [("part_ii_respondents_n", exactValue wmhRespondents),
       ("lifetime_trauma_exposure", exactValue traumaExposure)]),
   ("SRC.EMPM.KOENEN.WMH_PTSD.2017",
      [("lifetime_ptsd_trauma_exposed", exactValue ptsdGivenTrauma)]),
   ("SRC.EMPM.MORINA.PTSD_REMISSION.2014",
      [("cohort_participants_n", exactValue remissionParticipants),
       ("remission_share", remission)]),
   ("SRC.EMPM.FULHAM.RESTORATIVE.2023",
      [("general_recidivism_or", generalRecidivism),
       ("violent_recidivism_or", violentRecidivism),
       ("victim_satisfaction_d", victimSatisfaction)]),
   ("SRC.EMPM.HO.REACH_FORGIVENESS.2024",
      [("unforgiveness_smd", reachUnforgiveness)]),
   ("SRC.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004",
      [("group_process_d", groupProcess),
       ("individual_process_d", individualProcess),
       ("decision_only_d", decisionOnly)]),
   ("SRC.EMPM.COWDEN.GFS_SUFFERING.2026",
      [("wave_two_respondents_n", exactValue flourishingRespondents),
       ("countries_n", exactValue flourishingCountries),
       ("model_one_secure_flourishing_beta", flourishingModelOne),
       ("model_two_secure_flourishing_beta", flourishingModelTwo)]),
   ("SRC.EMPM.FALK.SWEDEN_VIOLENCE.2014",
      [("persistent_group_share", exactValue swedishPersistence)]),
   ("SRC.EMPM.FARRINGTON.CSDD_61.2013",
      [("chronic_age50_share", exactValue chronicAt50),
       ("life_course_persistent_age61_share", exactValue persistentAt61)]),
   ("SRC.EMPM.DUROSE.BJS_RECIDIVISM.2021",
      [("rearrest_year_one", exactValue rearrestOne),
       ("rearrest_year_three", exactValue rearrestThree),
       ("rearrest_year_five", exactValue rearrestFive)]),
   ("SRC.EMPM.BUYALSKAYA.HABITS_ML.2023",
      [("gym_median_formation_months", gymMonths),
       ("hospital_median_formation_shifts", hospitalShifts)]),
   ("SRC.EMPM.SINGH.HABITS_META.2024",
      [("formation_median_days", habitMedian),
       ("formation_mean_days", habitMean),
       ("formation_individual_days", habitIndividual)]),
   ("SRC.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023",
      [("elovainio_full_adjusted_hr", isolationAdjustedHazard)]),
   ("SRC.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018",
      [("settlers_land_tradeoff_refusal", exactValue landTradeoffRefusal)]),
   ("SRC.EMPM.ZHANG.CAMBRIAN_PARASITE.2020",
      [("deposit_age_ma", exactValue depositAgeMa),
       ("brachiopods_n", exactValue brachiopods),
       ("relative_host_biomass_difference", exactValue biomassDifference)]),
   ("SRC.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021",
      [("prevalence_samples_n", exactValue parasitismSamples),
       ("specimens_n", exactValue fossilSpecimens),
       ("paleozoic_median_prevalence", exactValue paleozoicMedian),
       ("mesozoic_median_prevalence", exactValue mesozoicMedian),
       ("cenozoic_median_prevalence", exactValue cenozoicMedian)]),
   ("SRC.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022",
      [("pbdb_collections_n", exactValue pbdbCollections),
       ("end_ordovician_genus_loss_pct", ordovicianLoss),
       ("end_devonian_genus_loss_pct", devonianLoss),
       ("end_permian_genus_loss_pct", permianLoss),
       ("end_triassic_genus_loss_pct", triassicLoss),
       ("end_cretaceous_genus_loss_pct", cretaceousLoss)]),
   ("SRC.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020",
      [("stratigraphic_ranges_n", exactValue stratigraphicRanges)]),
   ("SRC.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026",
      [("carlisle_metazoa_age_ma", metazoaAgeMa)]),
   ("SRC.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION",
      [("trout_acid_rocking_rate", exactValue troutAcid),
       ("trout_acid_morphine_rocking_rate", exactValue troutAcidMorphine),
       ("crab_shock_evacuation", exactValue crabShock),
       ("crab_control_evacuation", exactValue crabControl),
       ("bee_designated_feeder_unheated", exactValue beeUnheated),
       ("bee_designated_feeder_heated", exactValue beeHeated)]),
   ("SRC.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025",
      [("dutch_flocks_n", exactValue dutchFlocks),
       ("norwegian_birds_n", exactValue norwegianBirds),
       ("severe_lesions_rr", severeLesionsRR)]),
   ("SRC.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023",
      [("wild_terrestrial_biomass_mt", wildTerrestrialBiomass)]),
   ("SRC.EMPM.ACT_DR6.COSMOLOGY.2025",
      [("act_tau_h0", actTau),
       ("planck_act_h0", planckAct),
       ("p_act_lb_desi_dr1_h0", actDesiDr1),
       ("p_act_lb_desi_dr2_h0", actDesiDr2)]),
   ("SRC.EMPM.SPT3G_D1.COSMOLOGY.2026",
      [("spt_d1_h0", sptD1),
       ("spt_act_planck_h0", sptActPlanck)]),
   ("SRC.EMPM.TDCOSMO.LENSING_H0.2025",
      [("lenses_alone_h0", lensesAlone),
       ("lenses_pantheon_plus_h0", lensesPantheon),
       ("lenses_pantheon_slacs_sl2s_h0", lensesPantheonSlacs)]),
   ("SRC.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025",
      [("chsh_s", chsh)]),
   ("SRC.EMPM.PEW.GLOBAL_RELIGION.2025",
      [("composition_geographies_n", exactValue pewGeographies),
       ("christian_global_share", exactValue christianShare),
       ("muslim_global_share", exactValue muslimShare),
       ("unaffiliated_global_share", exactValue unaffiliatedShare),
       ("china_share_of_unaffiliated", exactValue chinaShareOfUnaffiliated)]),
   ("SRC.EMPM.WVS7.EVS_JOINT.2024",
      [("wvs7_respondents_n", exactValue wvsRespondents),
       ("joint_respondents_n", exactValue jointRespondents),
       ("q165_god_no", exactValue wvsNoGod),
       ("q173_atheist", exactValue wvsAtheist)]),
   ("SRC.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023",
      [("philosophers_atheism_share", exactValue philosophersAtheism),
       ("philosophers_theism_share", exactValue philosophersTheism),
       ("indirect_disbelief_share", indirectDisbelief),
       ("direct_disbelief_share", directDisbelief),
       ("impossible_item_control", impossibleItem)]),
   ("SRC.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION",
      [("meta_all_participants_n", exactValue csaMetaParticipants)]),
   ("SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R",
      [("us_published_rounded_share", exactValue usAccused),
       ("germany_published_rounded_share", exactValue germanAccused),
       ("australia_unweighted_share", exactValue australianRaw),
       ("australia_ministry_weighted_share", exactValue australianWeighted),
       ("static99r_participants_n", exactValue staticParticipants),
       ("static99r_auc", staticAuc)]),
   ("SRC.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL",
      [("claassen_cmd_share", exactValue claassenCmd),
       ("claassen_recovery_or", recoveryOR),
       ("monti_willful_modulation", exactValue montiCmd)]),
   ("SRC.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT",
      [("cheng_relative_affirmation_increase", exactValue affirmationIncrease),
       ("greenblatt_pre_rl_faking_share", preRlFaking),
       ("greenblatt_post_rl_faking_share", postRlFaking)]),
   ("SRC.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026",
      [("tyner_same_pattern_replication", samePattern),
       ("tyner_definitions_n", exactValue definitions),
       ("tyner_definition_span", definitionSpan),
       ("errington_three_of_five_share", exactValue threeOfFive)]),
   ("SRC.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026",
      [("sofi_undernourishment_share", undernourishment)]),
   ("SRC.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021",
      [("elsaesser_total_responses", exactValue 1004),
       ("elsaesser_viable_responses", exactValue 991),
       ("elsaesser_not_alone_share", exactValue (364 / 1000)),
       ("elsaesser_companion_witness_given_not_alone", exactValue (210 / 1000))])]

structure CachedStudyBound where
  sid : String
  label : String
  estimate : Estimate

def multiStudyCachedBounds : List CachedStudyBound :=
  studyTables.flatMap fun (sid, entries) =>
    entries.map fun (label, e) => ⟨sid, label, e⟩

def multiStudyQuerySpecs : List (String × String) :=
  multiStudyCachedBounds.map fun a => (a.sid, a.label)

def CachedBoundsMatchLive : Prop :=
  ∀ a ∈ multiStudyCachedBounds, ∃ b,
    lookupMultiStudyBound a.sid a.label = some b ∧
    b.lower = a.estimate.lower ∧ b.point = some a.estimate.point ∧ b.upper = a.estimate.upper

private def checkStudyTablesLinear :
    List (String × List (String × Estimate)) → List SourceRecord → Bool
  | [], [] => true
  | (sid, entries) :: ts, src :: srcs =>
    (src.id == sid) &&
    (match src.payload with
     | .empirical e =>
       entries.all fun (label, est) =>
         (e.quantitativeBounds.find? (fun entry => entry.1 == label)).any fun (_, b) =>
           decide (b.lower = est.lower ∧ b.point = some est.point ∧ b.upper = est.upper)
     | _ => false) &&
    checkStudyTablesLinear ts srcs
  | _, _ => false

private theorem listNoDups_nodup_local : ∀ {xs : List String}, listNoDups xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNoDups, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := fun hmem => by
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [h.1] at hc
      exact nomatch hc
    exact List.nodup_cons.mpr ⟨hnot, listNoDups_nodup_local h.2⟩

private theorem find?_src_of_mem_nodup :
    ∀ {xs : List SourceRecord} (_ : (xs.map SourceRecord.id).Nodup) {s : SourceRecord} (_ : s ∈ xs),
      xs.find? (fun r => r.id == s.id) = some s
  | [], _, _, hs => nomatch hs
  | x :: xs, hNodup, s, hs => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hs with rfl | htail
    · simp [List.find?]
    · have hne : x.id ≠ s.id := fun heq => hNodup.1 (heq ▸ List.mem_map.mpr ⟨s, htail, rfl⟩)
      simp [List.find?, beq_false_of_ne hne, find?_src_of_mem_nodup hNodup.2 htail]

private theorem checkStudyTablesLinear_mem :
    ∀ {ts : List (String × List (String × Estimate))} {srcs : List SourceRecord},
      checkStudyTablesLinear ts srcs = true →
      ∀ p ∈ ts, ∃ src ∈ srcs, src.id = p.1 ∧
        ∃ e, src.payload = .empirical e ∧
          ∀ q ∈ p.2, ∃ b, (e.quantitativeBounds.find? (fun entry => entry.1 == q.1)).map Prod.snd = some b ∧
            b.lower = q.2.lower ∧ b.point = some q.2.point ∧ b.upper = q.2.upper
  | [], [], _, _, hp => nomatch hp
  | (sid, entries) :: ts, src :: srcs, h, p, hp => by
    simp only [checkStudyTablesLinear, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hId, hPay⟩, hTail⟩
    rcases List.mem_cons.mp hp with rfl | hpTail
    · refine ⟨src, List.mem_cons_self .., hId, ?_⟩
      cases hP : src.payload with
      | empirical e =>
        rw [hP] at hPay
        refine ⟨e, rfl, fun q hq => ?_⟩
        have hqOk := List.all_eq_true.mp hPay q hq
        obtain ⟨pair, hFind, hEq⟩ := (Option.any_eq_true _ _).mp hqOk
        refine ⟨pair.2, ?_, of_decide_eq_true hEq⟩
        simp [hFind]
      | _ => rw [hP] at hPay; exact nomatch hPay
    · obtain ⟨s, hsMem, hsId, e, hsPay, hsEntries⟩ := checkStudyTablesLinear_mem hTail p hpTail
      exact ⟨s, List.mem_cons_of_mem _ hsMem, hsId, e, hsPay, hsEntries⟩
  | [], _ :: _, h, _, _ => by simp [checkStudyTablesLinear] at h
  | _ :: _, [], h, _, _ => by simp [checkStudyTablesLinear] at h

private theorem studyTables_linear_ok :
    checkStudyTablesLinear studyTables empiricalMultiStudySources = true := by
  decide +kernel

theorem multiStudy_cached_bounds_eq_live : CachedBoundsMatchLive := by
  have hNodup : (empiricalMultiStudySources.map SourceRecord.id).Nodup := by
    have hv := empiricalMultiStudySources_valid
    simp only [sourceIdsValid, Bool.and_eq_true] at hv
    exact listNoDups_nodup_local hv.2
  intro a ha
  unfold multiStudyCachedBounds at ha
  obtain ⟨p, hpMem, haMap⟩ := List.mem_flatMap.mp ha
  obtain ⟨q, hqMem, rfl⟩ := List.mem_map.mp haMap
  obtain ⟨src, hSrcMem, hSrcId, e, hPay, hEntries⟩ :=
    checkStudyTablesLinear_mem studyTables_linear_ok p hpMem
  obtain ⟨b, hBound, hEq⟩ := hEntries q hqMem
  refine ⟨b, ?_, hEq⟩
  unfold lookupMultiStudyBound
  have hFind : empiricalMultiStudySources.find? (fun s => s.id == p.1) = some src := by
    rw [← hSrcId]
    exact find?_src_of_mem_nodup hNodup hSrcMem
  simp [Option.bind, hFind, hPay, hBound]

def MultiStudyQueriesResolve : Prop :=
  (∀ q ∈ multiStudyQuerySpecs, ∃ b, lookupMultiStudyBound q.1 q.2 = some b ∧
    b.lower ≤ b.upper ∧ b.point.isSome = true) ∧
  (∀ s ∈ empiricalMultiStudySources, s.id ∈ multiStudyQuerySpecs.map Prod.fst)

/-- The ordered endpoints and populated point refer to the same live result.
Every source contributes at least one query. -/
theorem multiStudy_all_queries_resolve : MultiStudyQueriesResolve := by
  have ordered : (multiStudyCachedBounds.all fun a =>
      decide (a.estimate.lower ≤ a.estimate.upper)) = true := by decide +kernel
  have covered : (empiricalMultiStudySources.all fun s =>
      decide (s.id ∈ multiStudyQuerySpecs.map Prod.fst)) = true := by decide +kernel
  constructor
  · intro q hq
    change q ∈ multiStudyCachedBounds.map (fun a => (a.sid, a.label)) at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨b, hit, lo, pt, hi⟩ := multiStudy_cached_bounds_eq_live a ha
    have hle : a.estimate.lower ≤ a.estimate.upper := of_decide_eq_true (List.all_eq_true.mp ordered a ha)
    exact ⟨b, hit, by simpa only [lo, hi] using hle,
      by simp only [pt, Option.isSome_some]⟩
  · intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp covered s hs)

/-! ## Trauma and restorative outcomes -/

/-- PTSD prevalence is conditional on trauma exposure. Remission is conditional
on baseline PTSD. Cowden reports two adjusted coefficients. In REACH, a negative
change in unforgiveness is a positive change in the direction of forgiveness. -/
def TraumaAndRestorativeBracket : Prop :=
  (wmhRespondents = 68894 ∧ traumaExposure = 704 / 1000 ∧ ptsdGivenTrauma = 56 / 1000) ∧
  (remissionParticipants = 81642 ∧ remission.point = 440 / 1000 ∧
    remission.lower < remission.point ∧ remission.point < remission.upper) ∧
  (flourishingCountries = 22 ∧ flourishingRespondents = 128868 ∧
    flourishingModelOne.point = -22 / 100 ∧ flourishingModelTwo.point = -3 / 100 ∧
    flourishingModelOne.point < flourishingModelTwo.point ∧
    flourishingModelOne.upper < 0 ∧ flourishingModelTwo.upper < 0) ∧
  (generalRecidivism = ⟨72 / 100, 83 / 100, 95 / 100⟩ ∧ generalRecidivism.upper < 1) ∧
  (victimSatisfaction = ⟨39 / 100, 64 / 100, 88 / 100⟩ ∧ 0 < victimSatisfaction.lower) ∧
  (violentRecidivism = ⟨56 / 100, 88 / 100, 138 / 100⟩ ∧
    violentRecidivism.lower < 1 ∧ 1 < violentRecidivism.upper) ∧
  (decisionOnly = ⟨-24 / 100, -4 / 100, 16 / 100⟩ ∧
    decisionOnly.lower < 0 ∧ 0 < decisionOnly.upper) ∧
  (-reachUnforgiveness.point = 53 / 100 ∧ 0 < -reachUnforgiveness.upper ∧
    groupProcess.point = 82 / 100 ∧ 0 < groupProcess.lower ∧
    individualProcess.point = 166 / 100 ∧ 0 < individualProcess.lower)

theorem hinge2_multiStudy_trauma_and_restorative_bracket : TraumaAndRestorativeBracket := by
  unfold TraumaAndRestorativeBracket
  norm_num [wmhRespondents, traumaExposure, ptsdGivenTrauma, remissionParticipants, remission,
    flourishingCountries, flourishingRespondents, flourishingModelOne, flourishingModelTwo,
    generalRecidivism, victimSatisfaction, violentRecidivism, decisionOnly,
    reachUnforgiveness, groupProcess, individualProcess]

/-! ## Corpus overlap and five-stream clearance -/

/-- The four-bit sensitivity comparison gives each of the five streams the
calibrated sole-creator weight (`13`). Under the direct LR-level monotone
copy-star mixture (`empiricalJointLR`, NOT the generative shared-voice marginal
probability ratio `sharedVoiceMarginalLR`),
`empiricalJointLR c fiveEqualStreams = 13 * (13 - 12 * c) ^ 4`, which crosses
`16` at the irrational root `c* = (13 - (16 / 13)^(1/4)) / 12 ≈ 0.99556`.
`fiveStreamFourBitCrossover = 199 / 200` (`0.995`) is the strict lower rational
clearance bound for this LR-level mixture, and
`fiveStreamFourBitCrossoverUpper = 249 / 250` (`0.996`) is its strict upper
rational failure bound. Under the distinct generative shared-voice marginal
probability ratio (`p = 13/14`, `q = 1/14`), the exact four-bit crossover is
`sharedVoiceFiveStreamFourBitCrossover = 123759 / 162175 ≈ 0.7631` (see
`fiveStream_sharedVoice_vs_copyStar_bracket`). -/
def fiveEqualStreams : List Rat := List.replicate 5 (empiricalClassLR .soleCosmicCreator)

def fiveStreamFourBitCrossover : Rat := 199 / 200

def fiveStreamFourBitCrossoverUpper : Rat := 249 / 250

/-- Under the direct LR-level monotone copy-star mixture (`empiricalJointLR`),
five equal sole-creator streams (`13`) equal `13 * (13 - 12 * c) ^ 4`, strictly
clearing four bits (`16`) for every rational parameter `c ∈ [0, 199/200]` and
falling strictly below `16` for every `c ∈ [249/250, 1]` (exact boundary values
`371293` at `c = 0` and `13` at `c = 1`). See
`fiveStream_sharedVoice_vs_copyStar_bracket` for the exact comparison against
the generative shared-voice marginal probability ratio `sharedVoiceMarginalLR`. -/
theorem fiveStream_fourBit_crossover :
    (∀ c : Rat, empiricalJointLR c fiveEqualStreams = 13 * (13 - 12 * c) ^ 4) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ fiveStreamFourBitCrossover →
      16 < empiricalJointLR c fiveEqualStreams) ∧
    (∀ c : Rat, fiveStreamFourBitCrossoverUpper ≤ c → c ≤ 1 →
      empiricalJointLR c fiveEqualStreams < 16) ∧
    (empiricalJointLR 0 fiveEqualStreams = 371293 ∧
     empiricalJointLR 1 fiveEqualStreams = 13) := by
  have hFormula (c : Rat) :
      empiricalJointLR c fiveEqualStreams = 13 * (13 - 12 * c) ^ 4 := by
    have hRep := empiricalJointLR_replicate (c := c) (w := 13) (n := 5) (by norm_num) (by decide)
    have hFive : fiveEqualStreams = List.replicate 5 13 := rfl
    rw [hFive, hRep]
    ring
  have hGe1 : ∀ w ∈ fiveEqualStreams, (1 : Rat) ≤ w := by
    intro w hw
    have hEq : w = 13 := List.eq_of_mem_replicate hw
    rw [hEq]; norm_num
  have hLower : 16 < empiricalJointLR fiveStreamFourBitCrossover fiveEqualStreams := by
    rw [hFormula]; norm_num [fiveStreamFourBitCrossover]
  have hUpper : empiricalJointLR fiveStreamFourBitCrossoverUpper fiveEqualStreams < 16 := by
    rw [hFormula]; norm_num [fiveStreamFourBitCrossoverUpper]
  refine ⟨hFormula, ?_, ?_, ?_, ?_⟩
  · intro c _ hcLe
    exact lt_of_lt_of_le hLower (empiricalJointLR_antitone_c hcLe (by norm_num [fiveStreamFourBitCrossover]) hGe1)
  · intro c hcGe hc1
    exact lt_of_le_of_lt (empiricalJointLR_antitone_c hcGe hc1 hGe1) hUpper
  · rw [hFormula]; norm_num
  · rw [hFormula]; norm_num

/-- Companion weight-two five-stream four-bit crossover bracket under monotone
copy-star aggregation: `empiricalJointLR c [2, 2, 2, 2, 2] = 2 * (2 - c) ^ 4`
crosses `16` at `c* = 2 - 8^(1/4) ≈ 0.3182`, strictly clearing `16` for every
`c ∈ [0, 3/10]` and falling strictly below `16` for every `c ∈ [1/3, 1]`. -/
theorem fiveStream_weightTwo_fourBit_crossover :
    let ws : List Rat := List.replicate 5 2
    (∀ c : Rat, empiricalJointLR c ws = 2 * (2 - c) ^ 4) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ 3 / 10 → 16 < empiricalJointLR c ws) ∧
    (∀ c : Rat, 1 / 3 ≤ c → c ≤ 1 → empiricalJointLR c ws < 16) := by
  dsimp only
  have hFormula (c : Rat) : empiricalJointLR c (List.replicate 5 2) = 2 * (2 - c) ^ 4 := by
    have hRep := empiricalJointLR_replicate (c := c) (w := 2) (n := 5) (by norm_num) (by decide)
    rw [hRep]; ring
  have hGe1 : ∀ w ∈ List.replicate 5 (2 : Rat), (1 : Rat) ≤ w := by
    intro w hw
    rw [List.eq_of_mem_replicate hw]; norm_num
  have hLower : 16 < empiricalJointLR (3 / 10) (List.replicate 5 2) := by
    rw [hFormula]; norm_num
  have hUpper : empiricalJointLR (1 / 3) (List.replicate 5 2) < 16 := by
    rw [hFormula]; norm_num
  refine ⟨hFormula, ?_, ?_⟩
  · intro c _ hcLe
    exact lt_of_lt_of_le hLower (empiricalJointLR_antitone_c hcLe (by norm_num) hGe1)
  · intro c hcGe hc1
    exact lt_of_le_of_lt (empiricalJointLR_antitone_c hcGe hc1 hGe1) hUpper

/-- Comparative four-bit bracket contrasting the direct LR-level monotone
copy-star mixture (`empiricalJointLR`) and the generative shared-voice marginal
probability ratio (`sharedVoiceMarginalLR`) on five Laplace weight-13 witnesses
(`p = 13/14`, `q = 1/14`):
1. Both measured empirical corpus overlap rates (`excludingTwoWays = 82/35239`
   and `fathersVsSblgnt = 1099/61777`) lie strictly below BOTH crossovers
   (`123759/162175 < 199/200`) and strictly clear `16` under BOTH models.
2. In the high-overlap regime `c = 199/200`, the two models explicitly diverge
   across `16`: `sharedVoiceMarginalLR (199/200) (13/14) (1/14) 5 < 16 < empiricalJointLR (199/200) fiveEqualStreams`. -/
theorem fiveStream_sharedVoice_vs_copyStar_bracket :
    excludingTwoWays < sharedVoiceFiveStreamFourBitCrossover ∧
    fathersVsSblgnt < sharedVoiceFiveStreamFourBitCrossover ∧
    sharedVoiceFiveStreamFourBitCrossover < fiveStreamFourBitCrossover ∧
    16 < sharedVoiceMarginalLR excludingTwoWays (13 / 14) (1 / 14) 5 ∧
    16 < sharedVoiceMarginalLR fathersVsSblgnt (13 / 14) (1 / 14) 5 ∧
    sharedVoiceMarginalLR fiveStreamFourBitCrossover (13 / 14) (1 / 14) 5 < 16 ∧
    16 < empiricalJointLR fiveStreamFourBitCrossover fiveEqualStreams := by
  have hCmp := copyStar_vs_sharedVoiceMarginal_crossover
  have hExclLt : excludingTwoWays < sharedVoiceFiveStreamFourBitCrossover := by
    norm_num [excludingTwoWays, sharedVoiceFiveStreamFourBitCrossover]
  have hFathLt : fathersVsSblgnt < sharedVoiceFiveStreamFourBitCrossover := by
    norm_num [fathersVsSblgnt, sharedVoiceFiveStreamFourBitCrossover]
  have hOrder : sharedVoiceFiveStreamFourBitCrossover < fiveStreamFourBitCrossover := by
    norm_num [sharedVoiceFiveStreamFourBitCrossover, fiveStreamFourBitCrossover]
  refine ⟨hExclLt, hFathLt, hOrder,
    hCmp.2.2.2.2.2.1 excludingTwoWays (by norm_num [excludingTwoWays]) hExclLt,
    hCmp.2.2.2.2.2.1 fathersVsSblgnt (by norm_num [fathersVsSblgnt]) hFathLt,
    hCmp.2.2.2.2.2.2.2.2.1,
    fiveStream_fourBit_crossover.2.1 fiveStreamFourBitCrossover
      (by norm_num [fiveStreamFourBitCrossover]) le_rfl⟩

/-- Full-range `[0, 1]` dependence sensitivity certificate and skeptical
shared-tradition stress ladder under the Hinge 3 three-bit (`÷ 8`) MDL charge
for BOTH aggregation models on five equal sole-creator streams (`w = 13`,
Laplace probabilities `p = 13/14`, `q = 1/14`):

The measured `0.7%` verbatim overlap (`empiricalCrossStreamRate_4gramExcess ≈ 0.006965`,
rounded benchmark `7/1000`) is a shared-wording floor only: shared oral,
catechetical, or liturgical tradition without verbatim overlap could raise the
effective dependence parameter `c` substantially higher. Accordingly, this
theorem certifies the ENTIRE `[0, 1]` dependence curve (`[13/8, 371293/8]`) and
every skeptical benchmark (`25%`, `50%`, `75%`, `90%`, and `100%` total collapse
to a single voice) rather than resting on a single point estimate:

1. **Direct LR-level monotone copy-star mixture (`empiricalJointLR c fiveEqualStreams / 8`):**
   strictly antitone on `[0, 1]`, bounded in `[13/8, 371293/8]` with both
   endpoints attained (`c = 0 ↦ 371293/8`, `c = 1 ↦ 13/8`), and strictly above
   `1` everywhere on `[0, 1]`. Stress ladder: `> 45229` at the measured 4-gram
   excess floor `empiricalCrossStreamRate_4gramExcess`, `1413238735044253 / 31250000000`
   (`> 45223`) at exact `c = 7/1000`, `16250` at `c = 1/4`, `31213/8` (`> 3901`)
   at `c = 1/2`, `416` at `c = 3/4`, `190333/5000` (`> 38`) at `c = 9/10`, and
   `13/8` (`1.625 > 1`) at `c = 1`.
2. **Generative shared-voice marginal probability ratio (`sharedVoiceMarginalLR c (13/14) (1/14) 5 / 8`):**
   exact closed form `(371293 + 128115 * c) / (8 * (1 + 38415 * c))`, strictly
   antitone on `[0, 1]`, bounded in the exact same `[13/8, 371293/8]`
   interval (attaining both endpoints `371293/8` at `c = 0` and `13/8` at `c = 1`,
   and strictly above `1` everywhere on `[0, 1]`, never flipping direction even at 100%
   single-voice collapse), and less than or equal to the copy-star mixture on `[0, 1]`
   (strictly below on the open interior `(0, 1)`, equal at `c = 0` and `c = 1`).
   Stress ladder: `371293/8` at `c = 0`, `> 173` at `empiricalCrossStreamRate_4gramExcess`,
   `74437961/431848` (`> 172`) at `c = 7/1000`, `1613287/307352` (`> 5`) at `c = 1/4`,
   `870701/307336` (`> 2`) at `c = 1/2`, `1869517/921992` (`> 2`) at `c = 3/4`,
   `973193/553192` (`> 7/4`) at `c = 9/10`, and `13/8` (`1.625 > 1`) at `c = 1`. -/
theorem fiveStream_threeBit_fullRange_dependence_and_stress_table :
    -- 1. Direct LR-level copy-star full-range bracket, strict monotonicity, and direction invariance
    (∀ c : Rat, 0 ≤ c → c ≤ 1 →
      13 / 8 ≤ empiricalJointLR c fiveEqualStreams / 8 ∧
      empiricalJointLR c fiveEqualStreams / 8 ≤ 371293 / 8) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ 1 → 1 < empiricalJointLR c fiveEqualStreams / 8) ∧
    (∀ c₁ c₂ : Rat, 0 ≤ c₁ → c₁ < c₂ → c₂ ≤ 1 →
      empiricalJointLR c₂ fiveEqualStreams / 8 < empiricalJointLR c₁ fiveEqualStreams / 8) ∧
    -- 2. Explicit copy-star skeptical shared-tradition stress ladder (3-bit net odds)
    (empiricalJointLR 0 fiveEqualStreams / 8 = 371293 / 8 ∧
     45229 < empiricalJointLR empiricalCrossStreamRate_4gramExcess fiveEqualStreams / 8 ∧
     empiricalJointLR (7 / 1000) fiveEqualStreams / 8 = 1413238735044253 / 31250000000 ∧
     45223 < empiricalJointLR (7 / 1000) fiveEqualStreams / 8 ∧
     empiricalJointLR (1 / 4) fiveEqualStreams / 8 = 16250 ∧
     empiricalJointLR (1 / 2) fiveEqualStreams / 8 = 31213 / 8 ∧
     3901 < empiricalJointLR (1 / 2) fiveEqualStreams / 8 ∧
     empiricalJointLR (3 / 4) fiveEqualStreams / 8 = 416 ∧
     empiricalJointLR (9 / 10) fiveEqualStreams / 8 = 190333 / 5000 ∧
     38 < empiricalJointLR (9 / 10) fiveEqualStreams / 8 ∧
     empiricalJointLR 1 fiveEqualStreams / 8 = 13 / 8 ∧
     1 < empiricalJointLR 1 fiveEqualStreams / 8) ∧
    -- 3. Generative shared-voice marginal closed form, strict monotonicity, full-range bracket, and ordering
    (∀ c : Rat, sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 =
      (371293 + 128115 * c) / (8 * (1 + 38415 * c))) ∧
    (∀ c₁ c₂ : Rat, 0 ≤ c₁ → c₁ < c₂ → c₂ ≤ 1 →
      sharedVoiceMarginalLR c₂ (13 / 14) (1 / 14) 5 / 8 <
      sharedVoiceMarginalLR c₁ (13 / 14) (1 / 14) 5 / 8) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ 1 →
      13 / 8 ≤ sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ≤ 371293 / 8) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ 1 →
      1 < sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8) ∧
    (∀ c : Rat, 0 ≤ c → c ≤ 1 →
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ≤ empiricalJointLR c fiveEqualStreams / 8) ∧
    (∀ c : Rat, 0 < c → c < 1 →
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 < empiricalJointLR c fiveEqualStreams / 8) ∧
    -- 4. Explicit generative shared-voice skeptical shared-tradition stress ladder (3-bit net odds)
    (sharedVoiceMarginalLR 0 (13 / 14) (1 / 14) 5 / 8 = 371293 / 8 ∧
     173 < sharedVoiceMarginalLR empiricalCrossStreamRate_4gramExcess (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR (7 / 1000) (13 / 14) (1 / 14) 5 / 8 = 74437961 / 431848 ∧
     172 < sharedVoiceMarginalLR (7 / 1000) (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR (1 / 4) (13 / 14) (1 / 14) 5 / 8 = 1613287 / 307352 ∧
     5 < sharedVoiceMarginalLR (1 / 4) (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR (1 / 2) (13 / 14) (1 / 14) 5 / 8 = 870701 / 307336 ∧
     2 < sharedVoiceMarginalLR (1 / 2) (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR (3 / 4) (13 / 14) (1 / 14) 5 / 8 = 1869517 / 921992 ∧
     2 < sharedVoiceMarginalLR (3 / 4) (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR (9 / 10) (13 / 14) (1 / 14) 5 / 8 = 973193 / 553192 ∧
     7 / 4 < sharedVoiceMarginalLR (9 / 10) (13 / 14) (1 / 14) 5 / 8 ∧
     sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 5 / 8 = 13 / 8 ∧
     1 < sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 5 / 8) := by
  have hCopyForm : ∀ c : Rat, empiricalJointLR c fiveEqualStreams = 13 * (13 - 12 * c) ^ 4 :=
    fiveStream_fourBit_crossover.1
  have hCopyStrictAnti : ∀ c₁ c₂ : Rat, 0 ≤ c₁ → c₁ < c₂ → c₂ ≤ 1 →
      empiricalJointLR c₂ fiveEqualStreams / 8 < empiricalJointLR c₁ fiveEqualStreams / 8 := by
    intro c₁ c₂ _ hlt hc2
    rw [hCopyForm c₁, hCopyForm c₂]
    have ha : (0 : Rat) ≤ 13 - 12 * c₂ := by linarith
    have hab : 13 - 12 * c₂ < 13 - 12 * c₁ := by linarith
    have hpow : (13 - 12 * c₂) ^ 4 < (13 - 12 * c₁) ^ 4 := by
      have hsq : (13 - 12 * c₂) ^ 2 < (13 - 12 * c₁) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (13 - 12 * c₂), sq_nonneg (13 - 12 * c₁)]
    linarith
  have hCopyBracket : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
      13 / 8 ≤ empiricalJointLR c fiveEqualStreams / 8 ∧
      empiricalJointLR c fiveEqualStreams / 8 ≤ 371293 / 8 := by
    intro c hc0 hc1
    rw [hCopyForm c]
    have hLo : (1 : Rat) ≤ 13 - 12 * c := by linarith
    have hHi : 13 - 12 * c ≤ (13 : Rat) := by linarith
    have hPowLo : (1 : Rat) ≤ (13 - 12 * c) ^ 4 := by
      have hsq : (1 : Rat) ≤ (13 - 12 * c) ^ 2 := by nlinarith
      nlinarith
    have hPowHi : (13 - 12 * c) ^ 4 ≤ (13 : Rat) ^ 4 := by
      have hsq : (13 - 12 * c) ^ 2 ≤ (13 : Rat) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (13 - 12 * c)]
    constructor <;> linarith
  have hCopyGt1 : ∀ c : Rat, 0 ≤ c → c ≤ 1 → 1 < empiricalJointLR c fiveEqualStreams / 8 := by
    intro c hc0 hc1
    linarith [(hCopyBracket c hc0 hc1).1]
  have hCopyLadder :
      empiricalJointLR 0 fiveEqualStreams / 8 = 371293 / 8 ∧
      45229 < empiricalJointLR empiricalCrossStreamRate_4gramExcess fiveEqualStreams / 8 ∧
      empiricalJointLR (7 / 1000) fiveEqualStreams / 8 = 1413238735044253 / 31250000000 ∧
      45223 < empiricalJointLR (7 / 1000) fiveEqualStreams / 8 ∧
      empiricalJointLR (1 / 4) fiveEqualStreams / 8 = 16250 ∧
      empiricalJointLR (1 / 2) fiveEqualStreams / 8 = 31213 / 8 ∧
      3901 < empiricalJointLR (1 / 2) fiveEqualStreams / 8 ∧
      empiricalJointLR (3 / 4) fiveEqualStreams / 8 = 416 ∧
      empiricalJointLR (9 / 10) fiveEqualStreams / 8 = 190333 / 5000 ∧
      38 < empiricalJointLR (9 / 10) fiveEqualStreams / 8 ∧
      empiricalJointLR 1 fiveEqualStreams / 8 = 13 / 8 ∧
      1 < empiricalJointLR 1 fiveEqualStreams / 8 := by
    simp only [hCopyForm]
    norm_num [empiricalCrossStreamRate_4gramExcess]
  have hSvClosed : ∀ c : Rat, sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 =
      (371293 + 128115 * c) / (8 * (1 + 38415 * c)) := by
    intro c
    have hBase : sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 =
        (371293 + 128115 * c) / (1 + 38415 * c) := by
      dsimp [sharedVoiceMarginalLR]
      have hDen : c * (1 / 14 : Rat) + (1 - c) * (1 / 14) ^ 5 = (1 + 38415 * c) / 537824 := by ring
      have hNum : c * (13 / 14 : Rat) + (1 - c) * (13 / 14) ^ 5 = (371293 + 128115 * c) / 537824 := by ring
      rw [hNum, hDen, div_div_div_cancel_right₀ (by norm_num : (537824 : Rat) ≠ 0)]
    rw [hBase, div_div, mul_comm (1 + 38415 * c) 8]
  have hSvStrictAnti : ∀ c₁ c₂ : Rat, 0 ≤ c₁ → c₁ < c₂ → c₂ ≤ 1 →
      sharedVoiceMarginalLR c₂ (13 / 14) (1 / 14) 5 / 8 <
      sharedVoiceMarginalLR c₁ (13 / 14) (1 / 14) 5 / 8 := by
    intro c₁ c₂ hc1 hlt _
    rw [hSvClosed c₁, hSvClosed c₂]
    have hd1 : (0 : Rat) < 8 * (1 + 38415 * c₁) := by linarith
    have hd2 : (0 : Rat) < 8 * (1 + 38415 * c₂) := by linarith
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith
  have hSvBracket : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
      13 / 8 ≤ sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ≤ 371293 / 8 := by
    intro c hc0 hc1
    rw [hSvClosed c]
    have hd : (0 : Rat) < 8 * (1 + 38415 * c) := by linarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hd]
      linarith
    · rw [div_le_div_iff₀ hd (by norm_num)]
      linarith
  have hSvGt1 : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
      1 < sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 := by
    intro c hc0 hc1
    linarith [(hSvBracket c hc0 hc1).1]
  have hSvLeCopy : ∀ c : Rat, 0 ≤ c → c ≤ 1 →
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 ≤ empiricalJointLR c fiveEqualStreams / 8 := by
    intro c hc0 hc1
    rw [hSvClosed c, hCopyForm c]
    have hd : (0 : Rat) < 8 * (1 + 38415 * c) := by linarith
    rw [div_le_div_iff₀ hd (by norm_num)]
    have hIdent :
        13 * (13 - 12 * c) ^ 4 * (8 * (1 + 38415 * c)) - (371293 + 128115 * c) * 8 =
        8 * c * (1 - c) *
          (14261721552 * (1 - c) ^ 3 +
           4384585296 * c * (1 - c) ^ 2 +
           501918768 * c ^ 2 * (1 - c) +
           23600304 * c ^ 3) := by ring
    have hNonneg : (0 : Rat) ≤
        8 * c * (1 - c) *
          (14261721552 * (1 - c) ^ 3 +
           4384585296 * c * (1 - c) ^ 2 +
           501918768 * c ^ 2 * (1 - c) +
           23600304 * c ^ 3) := by
      have h1mc : 0 ≤ 1 - c := by linarith
      have hTerm1 : 0 ≤ 14261721552 * (1 - c) ^ 3 := by positivity
      have hTerm2 : 0 ≤ 4384585296 * c * (1 - c) ^ 2 := by positivity
      have hTerm3 : 0 ≤ 501918768 * c ^ 2 * (1 - c) := by positivity
      have hTerm4 : 0 ≤ 23600304 * c ^ 3 := by positivity
      have hProd : 0 ≤ 8 * c * (1 - c) := by positivity
      nlinarith
    linarith
  have hSvLtCopy : ∀ c : Rat, 0 < c → c < 1 →
      sharedVoiceMarginalLR c (13 / 14) (1 / 14) 5 / 8 < empiricalJointLR c fiveEqualStreams / 8 := by
    intro c hc0 hc1
    rw [hSvClosed c, hCopyForm c]
    have hd : (0 : Rat) < 8 * (1 + 38415 * c) := by linarith
    rw [div_lt_div_iff₀ hd (by norm_num)]
    have hIdent :
        13 * (13 - 12 * c) ^ 4 * (8 * (1 + 38415 * c)) - (371293 + 128115 * c) * 8 =
        8 * c * (1 - c) *
          (14261721552 * (1 - c) ^ 3 +
           4384585296 * c * (1 - c) ^ 2 +
           501918768 * c ^ 2 * (1 - c) +
           23600304 * c ^ 3) := by ring
    have hPos : (0 : Rat) <
        8 * c * (1 - c) *
          (14261721552 * (1 - c) ^ 3 +
           4384585296 * c * (1 - c) ^ 2 +
           501918768 * c ^ 2 * (1 - c) +
           23600304 * c ^ 3) := by
      have h1mc : 0 < 1 - c := by linarith
      have hPoly : (0 : Rat) <
          14261721552 * (1 - c) ^ 3 +
          4384585296 * c * (1 - c) ^ 2 +
          501918768 * c ^ 2 * (1 - c) +
          23600304 * c ^ 3 := by positivity
      have hProd : (0 : Rat) < 8 * c * (1 - c) := by positivity
      exact mul_pos hProd hPoly
    linarith
  have hSvLadder :
      sharedVoiceMarginalLR 0 (13 / 14) (1 / 14) 5 / 8 = 371293 / 8 ∧
      173 < sharedVoiceMarginalLR empiricalCrossStreamRate_4gramExcess (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR (7 / 1000) (13 / 14) (1 / 14) 5 / 8 = 74437961 / 431848 ∧
      172 < sharedVoiceMarginalLR (7 / 1000) (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR (1 / 4) (13 / 14) (1 / 14) 5 / 8 = 1613287 / 307352 ∧
      5 < sharedVoiceMarginalLR (1 / 4) (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR (1 / 2) (13 / 14) (1 / 14) 5 / 8 = 870701 / 307336 ∧
      2 < sharedVoiceMarginalLR (1 / 2) (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR (3 / 4) (13 / 14) (1 / 14) 5 / 8 = 1869517 / 921992 ∧
      2 < sharedVoiceMarginalLR (3 / 4) (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR (9 / 10) (13 / 14) (1 / 14) 5 / 8 = 973193 / 553192 ∧
      7 / 4 < sharedVoiceMarginalLR (9 / 10) (13 / 14) (1 / 14) 5 / 8 ∧
      sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 5 / 8 = 13 / 8 ∧
      1 < sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 5 / 8 := by
    simp only [hSvClosed]
    norm_num [empiricalCrossStreamRate_4gramExcess]
  exact ⟨hCopyBracket, hCopyGt1, hCopyStrictAnti, hCopyLadder,
    hSvClosed, hSvStrictAnti, hSvBracket, hSvGt1, hSvLeCopy, hSvLtCopy, hSvLadder⟩

def CorpusObservations : Prop :=
  (dssWords = 500995 ∧ samaritanWords = 114891 ∧ fathersTokens = 63220 ∧ markWitnesses = 284) ∧
  (baraTargets = 53 ∧ baraNearMalak = 0 ∧ baraNearMalak / baraTargets = 0 ∧
    avadTargets = 94 ∧ avadNearMalak = 0 ∧ avadNearMalak / avadTargets = 0) ∧
  (twoWays = 133 / 2136 ∧ excludingTwoWays = 82 / 35239 ∧
    20 * excludingTwoWays < twoWays ∧ excludingTwoWays < withinIgnatius ∧
    withinIgnatius < ignatiusVsSblgnt ∧ ignatiusVsSblgnt < twoWays) ∧
  (fathersVsSblgnt = 1099 / 61777 ∧ excludingTwoWays < fathersVsSblgnt ∧
    fathersVsSblgnt < 2 / 100 ∧ fathersVsSblgnt < fiveStreamFourBitCrossover ∧
    excludingTwoWays < fiveStreamFourBitCrossover) ∧
  ([vaticanus, sinaiticus, majorityText, papyrus45] = [59 / 74, 21 / 29, 65 / 141, 6 / 19] ∧
    papyrus45 < majorityText ∧ majorityText < sinaiticus ∧ sinaiticus < vaticanus) ∧
  (iesous = 607 / 607 ∧ christos = 329 / 329 ∧ iesous = 1 ∧ christos = 1) ∧
  (transcribedPages = 56315 / 2149278 ∧ 0 < transcribedPages ∧
    transcribedPages < 3 / 100 ∧ 97 / 100 < 1 - transcribedPages)

def ClearsCalibratedBundles (c : Rat) : Prop :=
  ∀ ws ∈ sensitivityBundles,
    strictMDLThreshold < empiricalJointLR c ws ∧ bridgeMDLThreshold < empiricalJointLR c ws

def PrimaryCorpusBracket : Prop :=
  CorpusObservations ∧
  16 < empiricalJointLR fiveStreamFourBitCrossover fiveEqualStreams ∧
  empiricalJointLR fiveStreamFourBitCrossoverUpper fiveEqualStreams < 16 ∧
  16 < empiricalJointLR excludingTwoWays fiveEqualStreams ∧
  16 < empiricalJointLR fathersVsSblgnt fiveEqualStreams ∧
  ClearsCalibratedBundles excludingTwoWays ∧ ClearsCalibratedBundles fathersVsSblgnt

/-- The two measured overlaps serve as sensitivity inputs to both comparisons.
The coverage fraction uses all NTVMR pages, including the untranscribed pages. -/
theorem hinge3_multiTradition_primary_corpus_bracket : PrimaryCorpusBracket := by
  have atRate (c : Rat) (h0 : 0 ≤ c) (h1 : c ≤ 1 / 10) (hx : c ≤ fiveStreamFourBitCrossover) :
      16 < empiricalJointLR c fiveEqualStreams ∧ ClearsCalibratedBundles c :=
    ⟨fiveStream_fourBit_crossover.2.1 c h0 hx,
      clearance_throughout_overlap_range c h0 h1⟩
  have excl := atRate excludingTwoWays
    (by norm_num [excludingTwoWays]) (by norm_num [excludingTwoWays])
    (by norm_num [excludingTwoWays, fiveStreamFourBitCrossover])
  have allWorks := atRate fathersVsSblgnt
    (by norm_num [fathersVsSblgnt]) (by norm_num [fathersVsSblgnt])
    (by norm_num [fathersVsSblgnt, fiveStreamFourBitCrossover])
  have hObs : CorpusObservations := by
    unfold CorpusObservations
    norm_num [dssWords, samaritanWords, fathersTokens, markWitnesses,
      baraTargets, baraNearMalak, avadTargets, avadNearMalak,
      twoWays, excludingTwoWays, withinIgnatius, ignatiusVsSblgnt,
      fathersVsSblgnt, fiveStreamFourBitCrossover,
      vaticanus, sinaiticus, majorityText, papyrus45,
      iesous, christos, transcribedPages]
  have hBracketLo : 16 < empiricalJointLR fiveStreamFourBitCrossover fiveEqualStreams :=
    fiveStream_fourBit_crossover.2.1 fiveStreamFourBitCrossover
      (by norm_num [fiveStreamFourBitCrossover]) le_rfl
  have hBracketHi : empiricalJointLR fiveStreamFourBitCrossoverUpper fiveEqualStreams < 16 :=
    fiveStream_fourBit_crossover.2.2.1 fiveStreamFourBitCrossoverUpper
      le_rfl (by norm_num [fiveStreamFourBitCrossoverUpper])
  exact ⟨hObs, hBracketLo, hBracketHi, excl.1, allWorks.1, excl.2, allWorks.2⟩

/-! ## Persistence, observation horizon and habit formation -/

def sampsonHighRate : Rat :=
  (hinge4EmpiricalDesistanceCapNum : Rat) / hinge4EmpiricalDesistanceCapDen

private abbrev WithinPersistenceBracket (r : Rat) : Prop :=
  10 / 1000 ≤ r ∧ r ≤ 54 / 392 ∧ r < 1

/-- The two CSDD estimates use different ages and denominators. Rearrest is
cumulative follow-up. Formation time is in days for Singh, months for the gym
cohort and shifts for the hospital cohort. -/
def PersistenceAndHabitBracket : Prop :=
  ([swedishPersistence, sampsonHighRate, chronicAt50, persistentAt61] =
    [10 / 1000, 32 / 1000, 28 / 409, 54 / 392]) ∧
  (WithinPersistenceBracket swedishPersistence ∧ WithinPersistenceBracket sampsonHighRate ∧
    WithinPersistenceBracket chronicAt50 ∧ WithinPersistenceBracket persistentAt61) ∧
  (swedishPersistence < sampsonHighRate ∧ sampsonHighRate < chronicAt50 ∧
    chronicAt50 < persistentAt61) ∧
  ([rearrestOne, rearrestThree, rearrestFive] = [368 / 1000, 615 / 1000, 708 / 1000] ∧
    rearrestOne < rearrestThree ∧ rearrestThree < rearrestFive) ∧
  (habitIndividual.endpoints = (4, 335) ∧ habitMedian.endpoints = (59, 66) ∧
    habitMean.endpoints = (106, 154) ∧ habitIndividual.lower < habitMedian.lower ∧
    habitMedian.upper = (hinge4EmpiricalHabitMedianDays : Rat) ∧ habitMedian.upper < habitMean.lower ∧
    habitMean.upper < habitIndividual.upper) ∧
  (gymMonths.endpoints = (4, 7) ∧ hospitalShifts.endpoints = (9, 10))

theorem hinge4_multiCohort_persistence_and_habit_bracket : PersistenceAndHabitBracket := by
  unfold PersistenceAndHabitBracket
  norm_num [WithinPersistenceBracket, swedishPersistence, sampsonHighRate, hinge4EmpiricalDesistanceCapNum,
    hinge4EmpiricalDesistanceCapDen, chronicAt50, persistentAt61,
    rearrestOne, rearrestThree, rearrestFive,
    Estimate.endpoints, habitIndividual, habitMedian, habitMean,
    hinge4EmpiricalHabitMedianDays, gymMonths, hospitalShifts]

/-! ## Deep time, animal responses and husbandry -/

/-- PBDB records percent of genera lost. Convert the point estimates to
fractions before comparing events. Their uncertainty intervals remain in
percentage points in the cache. -/
def genusLossFraction (event : Estimate) : Rat := event.point / 100

def EcologyObservations : Prop :=
  (depositAgeMa = 512 ∧ 500 < depositAgeMa ∧ brachiopods = 429 ∧
    biomassDifference = -2608 / 10000 ∧ biomassDifference < 0) ∧
  (fossilSpecimens = 99232 ∧ parasitismSamples = 373 ∧
    [paleozoicMedian, mesozoicMedian, cenozoicMedian] = [5 / 100, 4 / 100, 10 / 100] ∧
    0 < paleozoicMedian ∧ 0 < mesozoicMedian ∧ 0 < cenozoicMedian) ∧
  (pbdbCollections = 124605 ∧ genusLossFraction permianLoss = 75 / 100 ∧
    42 / 100 ≤ genusLossFraction ordovicianLoss ∧ 42 / 100 ≤ genusLossFraction devonianLoss ∧
    42 / 100 ≤ genusLossFraction permianLoss ∧ 42 / 100 ≤ genusLossFraction triassicLoss ∧
    genusLossFraction cretaceousLoss = 42 / 100 ∧
    genusLossFraction devonianLoss < genusLossFraction ordovicianLoss ∧
    genusLossFraction ordovicianLoss < genusLossFraction triassicLoss ∧
    genusLossFraction triassicLoss < genusLossFraction permianLoss) ∧
  (troutAcidMorphine < troutAcid ∧ crabControl < crabShock ∧ beeHeated < beeUnheated) ∧
  (dutchFlocks = 113380 ∧ norwegianBirds = 420300 ∧
    severeLesionsRR.point = 58 / 10 ∧ 1 < severeLesionsRR.lower ∧ 1 < severeLesionsRR.point)

def DeepTimeEcologyAndSentienceBracket : Prop :=
  EcologyObservations ∧ 0 < hinge5EmpiricalReserveWeight ∧
  0 < hinge5EmpiricalSelectiveCap ∧ hinge5EmpiricalSelectiveCap < 1 ∧
  StrictAnti (fun n : Nat => hinge5EmpiricalSelectiveCap ^ n)

/-- The trout, crab and bee contrasts retain their experimental controls.
The reserve is calibrated from squid survival. Applying the selective cap
across independent episodes gives a strictly decreasing geometric sequence. -/
theorem hinge5_deepTime_ecology_and_sentience_bracket : DeepTimeEcologyAndSentienceBracket := by
  have pos : 0 < hinge5EmpiricalSelectiveCap := by
    norm_num [hinge5EmpiricalSelectiveCap]
  have ltOne : hinge5EmpiricalSelectiveCap < 1 := by
    norm_num [hinge5EmpiricalSelectiveCap]
  have hRes : 0 < hinge5EmpiricalReserveWeight := by
    norm_num [hinge5EmpiricalReserveWeight]
  have hEco : EcologyObservations := by
    unfold EcologyObservations
    norm_num [depositAgeMa, brachiopods, biomassDifference, fossilSpecimens, parasitismSamples,
      paleozoicMedian, mesozoicMedian, cenozoicMedian, pbdbCollections, genusLossFraction,
      permianLoss, ordovicianLoss, devonianLoss, triassicLoss, cretaceousLoss,
      troutAcidMorphine, troutAcid, crabControl, crabShock, beeHeated, beeUnheated,
      dutchFlocks, norwegianBirds, severeLesionsRR]
  refine ⟨hEco, hRes, pos, ltOne, ?_⟩
  intro m n hmn
  exact pow_lt_pow_right_of_lt_one₀ pos ltOne hmn

/-! ## Expansion-rate probes and population denominators -/

/-- Hubble estimates use km/s/Mpc. The early fits include shared inputs.
The late bracket is a range of central fits. The Pantheon+ lensing interval
itself extends below 71. Pew counts countries and territories, and its China
fraction conditions on being globally unaffiliated. -/
def CosmologyAndDemographyBracket : Prop :=
  ([actTau.point, actDesiDr2.point, sptD1.point, sptActPlanck.point] =
    [6611 / 100, 6843 / 100, 6666 / 100, 6719 / 100]) ∧
  (actTau.upper < 69 ∧ planckAct.upper < 69 ∧ actDesiDr1.upper < 69 ∧ actDesiDr2.upper < 69 ∧
    sptD1.upper < 69 ∧ sptActPlanck.upper < 69) ∧
  (lensesPantheon.point = 716 / 10 ∧ lensesPantheonSlacs.point = 743 / 10 ∧
    71 < lensesPantheon.point ∧ lensesPantheon.point < lensesAlone.point ∧
    lensesAlone.point < lensesPantheonSlacs.point ∧ lensesPantheon.lower < 71 ∧
    lensesPantheon.lower < actDesiDr2.upper) ∧
  (pewGeographies = 201 ∧ christianShare = 288 / 1000 ∧ muslimShare = 256 / 1000 ∧
    unaffiliatedShare = 242 / 1000 ∧ chinaShareOfUnaffiliated = 671 / 1000) ∧
  (wvsRespondents = 97220 ∧ jointRespondents = 156658 ∧
    wvsNoGod = 191 / 1000 ∧ wvsAtheist = 89 / 1000 ∧ wvsAtheist < wvsNoGod) ∧
  (philosophersAtheism = 1185 / 1770 ∧ philosophersTheism = 335 / 1770 ∧
    philosophersTheism < philosophersAtheism) ∧
  (directDisbelief.point = 17 / 100 ∧ indirectDisbelief.point = 26 / 100 ∧
    directDisbelief.point < indirectDisbelief.point ∧ impossibleItem.point = 340 / 1000)

theorem multiProbe_cosmology_and_demography_bracket : CosmologyAndDemographyBracket := by
  unfold CosmologyAndDemographyBracket
  norm_num [actTau, planckAct, actDesiDr1, actDesiDr2, sptD1, sptActPlanck,
    lensesPantheon, lensesAlone, lensesPantheonSlacs,
    pewGeographies, christianShare, muslimShare, unaffiliatedShare, chinaShareOfUnaffiliated,
    wvsRespondents, jointRespondents, wvsNoGod, wvsAtheist,
    philosophersAtheism, philosophersTheism, directDisbelief, indirectDisbelief, impossibleItem]

/-! ## Safeguarding, covert responses and replication outcomes -/

private abbrev WithinClergyBracket (r : Rat) : Prop :=
  0 < r ∧ 40 / 1000 ≤ r ∧ r ≤ 70 / 1000

/-- Clergy shares concern recorded allegations. The US and German shares use
published rounding and the Australian estimate weights ministry duration.
Static-99R measures discrimination in a separate sample. The CMD cohorts use
different response tasks. Tyner and Errington use different replication criteria. -/
def SafeguardingCmdAiReplicabilityBracket : Prop :=
  ([usAccused, germanAccused, australianWeighted] = [40 / 1000, 44 / 1000, 70 / 1000] ∧
    WithinClergyBracket usAccused ∧ WithinClergyBracket germanAccused ∧
    WithinClergyBracket australianWeighted ∧ australianRaw < australianWeighted) ∧
  (staticParticipants = 71515 ∧ staticAuc.point = 689 / 1000 ∧
    1 / 2 < staticAuc.lower ∧ 1 / 2 < staticAuc.point) ∧
  (claassenCmd = 16 / 104 ∧ montiCmd = 5 / 54 ∧ 0 < montiCmd ∧ montiCmd < claassenCmd ∧
    recoveryOR.point = 46 / 10 ∧ 1 < recoveryOR.lower ∧ 1 < recoveryOR.point) ∧
  (preRlFaking.point = 119 / 1000 ∧ postRlFaking.point = 784 / 1000 ∧
    preRlFaking.point < postRlFaking.point ∧ preRlFaking.upper < postRlFaking.lower ∧
    affirmationIncrease = 49 / 100 ∧ 0 < affirmationIncrease) ∧
  (samePattern.point = 151 / 274 ∧ definitions = 13 ∧
    definitionSpan.endpoints = (286 / 1000, 748 / 1000) ∧ definitionSpan.point = samePattern.point ∧
    definitionSpan.lower < samePattern.point ∧ samePattern.point < definitionSpan.upper ∧
    threeOfFive = 51 / 112 ∧ definitionSpan.lower < threeOfFive ∧ threeOfFive < definitionSpan.upper)

theorem multiJurisdiction_safeguarding_cmd_ai_replicability_bracket :
    SafeguardingCmdAiReplicabilityBracket := by
  unfold SafeguardingCmdAiReplicabilityBracket
  norm_num [WithinClergyBracket, usAccused, germanAccused, australianWeighted, australianRaw,
    staticParticipants, staticAuc, claassenCmd, montiCmd, recoveryOR,
    preRlFaking, postRlFaking, affirmationIncrease,
    samePattern, definitions, Estimate.endpoints, definitionSpan, threeOfFive]

theorem multiStudyMetaCalibration_master_verified :
    MultiStudyQueriesResolve ∧ CachedBoundsMatchLive ∧ TraumaAndRestorativeBracket ∧
    PrimaryCorpusBracket ∧ PersistenceAndHabitBracket ∧ DeepTimeEcologyAndSentienceBracket ∧
    CosmologyAndDemographyBracket ∧ SafeguardingCmdAiReplicabilityBracket := by
  exact ⟨multiStudy_all_queries_resolve, multiStudy_cached_bounds_eq_live,
    hinge2_multiStudy_trauma_and_restorative_bracket, hinge3_multiTradition_primary_corpus_bracket,
    hinge4_multiCohort_persistence_and_habit_bracket, hinge5_deepTime_ecology_and_sentience_bracket,
    multiProbe_cosmology_and_demography_bracket,
    multiJurisdiction_safeguarding_cmd_ai_replicability_bracket⟩

end DDF.Kernel.MultiStudyMetaCalibration
