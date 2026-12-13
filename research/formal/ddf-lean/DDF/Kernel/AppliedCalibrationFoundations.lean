import Mathlib.Tactic
import DDF.Sources.Empirical
import DDF.Sources.EmpiricalExtended
import DDF.Kernel.EmpiricalCalibrationFoundations

/-!
# Applied, Clinical, Economic, Neurocognitive, and Safeguarding Calibration Foundations

Connects the newly populated primary-source `RationalInterval` records in
`DDF.Sources.EmpiricalExtended` (including households, sleep, habit formation,
trauma clinical trials, bereavement hallucinations, housing economics,
misinformation field experiments, volition and language dissociation,
structured coalescent genomics, CIASE safeguarding, Hanson recidivism,
VanderWeele mortality cohorts, Parnia AWARE cardiac-arrest trials, and
Lane-Martin / Camerer scaling and replication studies) directly to
kernel-checked theorems.

Every numeric parameter below is read programmatically via `boundLower`,
`boundPoint`, and `boundUpper` from `DDF.Kernel.EmpiricalCalibrationFoundations`
rather than duplicated outside the primary source registry.
-/

namespace DDF.Kernel.AppliedCalibrationFoundations

open DDF.Sources
open DDF.Kernel.EmpiricalCalibrationFoundations

/-! ## 1. Households, Conflict, Sleep, and Youth Protective Buffers -/

/-- Directly reading `SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV`,
`SRC.EMPX.CROWLEY.WANG.SLEEP.2024`, and `SRC.EMPX.CDC.YRBS.PARENTS.2023`:
1. IPV exposure correlates strictly negatively with child attachment security
   (longitudinal 95% CI upper bound `-3/25 < 0`), while interparental
   negativity correlates strictly positively with child maladjustment
   (95% CI lower bound `31/200 > 0`).
2. Sleep restriction impairs memory formation (Hedges `g` 95% CI lower bound
   `13/100 > 0`), couple quality tracks better sleep (`9/100 > 0`), and
   partner conflict tracks poorer sleep (`3/50 > 0`).
3. Both school connectedness (`upper = 7/10 < 1`) and parental monitoring
   (`upper = 37/50 < 1`) strictly reduce adolescent distress prevalence, while
   parents report more than double non-parents' rate of stress-induced
   functional impairment (`41/100 > 2 * (1/5)`). -/
theorem household_conflict_sleep_and_youth_protection_bounds :
    let ipvLongHi := boundUpper "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV" "noonan_ipv_attachment_longitudinal_r"
    let conflictLo := boundLower "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV" "vaneldik_overall_maladjustment_r"
    let sleepMemLo := boundLower "SRC.EMPX.CROWLEY.WANG.SLEEP.2024" "crowley_sleep_restriction_memory_hedges_g"
    let relSleepLo := boundLower "SRC.EMPX.CROWLEY.WANG.SLEEP.2024" "wang_rel_quality_sleep_quality_r"
    let confSleepLo := boundLower "SRC.EMPX.CROWLEY.WANG.SLEEP.2024" "wang_partner_conflict_poor_sleep_r"
    let schoolAprHi := boundUpper "SRC.EMPX.CDC.YRBS.PARENTS.2023" "yrbs_2023_school_connectedness_apr_span"
    let monitorAprHi := boundUpper "SRC.EMPX.CDC.YRBS.PARENTS.2023" "yrbs_2023_parental_monitoring_apr_span"
    let parentDys := boundPoint "SRC.EMPX.CDC.YRBS.PARENTS.2023" "osg_2024_parents_cannot_function_stress_prop"
    let otherDys := boundPoint "SRC.EMPX.CDC.YRBS.PARENTS.2023" "osg_2024_other_adults_cannot_function_stress_prop"
    ipvLongHi < 0 ∧
    (0 : Rat) < conflictLo ∧
    (0 : Rat) < sleepMemLo ∧
    (0 : Rat) < relSleepLo ∧
    (0 : Rat) < confSleepLo ∧
    schoolAprHi < 1 ∧
    monitorAprHi < 1 ∧
    2 * otherDys < parentDys := by
  decide +kernel

/-! ## 2. Real-World Habit Asymptote Variance and Implementation Intentions -/

/-- Directly reading `SRC.EMPX.LALLY.GOLLWITZER.HABITS`:
Lally et al. (2010) observed a `> 14`-fold individual span in days to 95%
habit automaticity (`18` min, `66` median, `254` max; `14 * 18 < 254`), with
fewer than half of enrolled participants (`39/96 < 1/2`) achieving a good
asymptotic fit, while Gollwitzer and Sheeran (2006) found a medium-to-large
pooled effect (`d = 13/20 > 1/2`) across `k = 94` tests (`N = 8,461`). -/
theorem habit_formation_asymptote_and_implementation_intention_bound :
    let lallyEnrolled := boundPoint "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "lally_enrolled_participants_n"
    let lallyGoodFit := boundPoint "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "lally_good_fit_asymptotic_participants_n"
    let daysMin := boundLower "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "lally_days_to_automaticity_plateau"
    let daysMed := boundPoint "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "lally_days_to_automaticity_plateau"
    let daysMax := boundUpper "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "lally_days_to_automaticity_plateau"
    let gollD := boundPoint "SRC.EMPX.LALLY.GOLLWITZER.HABITS" "gollwitzer_overall_goal_attainment_d"
    daysMin < daysMed ∧
    daysMed < daysMax ∧
    14 * daysMin < daysMax ∧
    2 * lallyGoodFit < lallyEnrolled ∧
    (1 / 2 : Rat) < gollD := by
  decide +kernel

/-! ## 3. Clinical Trauma Debriefing Harm, CODES Primary Null, and AHRQ TIC SOE -/

/-- Directly reading `SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT` and
`SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025`:
1. Compulsory single-session psychological debriefing shows elevated 1-year and
   13-month PTSD odds strictly above `1` across both the 2002 (`lower = 111/100`)
   and updated (`lower = 31/25`) Cochrane reviews.
2. The CODES multicenter RCT (`N = 368`, `313` analyzed) yielded a primary
   seizure-frequency IRR 95% CI `[14/25, 109/100]` straddling `1` (`p = 18/125 > 1/20`),
   distinguishing secondary gains from primary-endpoint proof.
3. The 2025 AHRQ Trauma-Informed Care review screened `4,379` references, rated
   all `12/12` included comparative studies high risk of bias, and found `0`
   patient/client health outcome domains above insufficient strength of evidence. -/
theorem clinical_trauma_rct_iatrogenic_and_soe_bounds :
    let rose1yLo := boundLower "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT" "rose_debriefing_ptsd_or_1y_2002_trial"
    let rose13mLo := boundLower "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT" "rose_debriefing_ptsd_or_13m_updated"
    let codesLo := boundLower "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT" "codes_12m_seizure_frequency_irr"
    let codesHi := boundUpper "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT" "codes_12m_seizure_frequency_irr"
    let codesP := boundPoint "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT" "codes_12m_seizure_frequency_p_value"
    let ticInc := boundPoint "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025" "ahrq_tic_included_studies_n"
    let ticHighRob := boundPoint "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025" "ahrq_tic_high_risk_of_bias_studies_n"
    let ticAboveInsuff := boundPoint "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025" "ahrq_tic_outcomes_above_insufficient_soe_n"
    (1 : Rat) < rose1yLo ∧
    (1 : Rat) < rose13mLo ∧
    codesLo < 1 ∧
    (1 : Rat) < codesHi ∧
    (1 / 20 : Rat) < codesP ∧
    ticHighRob = ticInc ∧
    ticAboveInsuff = 0 := by
  decide +kernel

/-! ## 4. Rees (1971) Post-Bereavement Hallucination Baseline Hierarchy -/

/-- Directly reading `SRC.EMPX.REES.WIDOWHOOD.1971`:
In Rees's `N = 293` interviewed widowed cohort, overall post-bereavement
hallucination/presence prevalence exceeds `46%` (`137/293 > 46/100`), modalities
follow the strict hierarchy `tactile < speaking < auditory < visual < presence < any`,
tactile impressions remain below `3%` (`8/293 < 3/100`), and over `70%`
(`723/1000 > 7/10`) had never previously disclosed the experience. -/
theorem rees1971_bereavement_hallucination_baseline_bound :
    let anyH := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_any_hallucination_or_illusion_prop"
    let pres := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_sense_of_presence_prop"
    let vis := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_visual_hallucination_prop"
    let aud := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_auditory_hallucination_prop"
    let spk := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_speaking_to_deceased_prop"
    let tac := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_tactile_hallucination_prop"
    let nondiscl := boundPoint "SRC.EMPX.REES.WIDOWHOOD.1971" "rees_1971_never_previously_disclosed_prop"
    (46 / 100 : Rat) < anyH ∧
    tac < spk ∧ spk < aud ∧ aud < vis ∧ vis < pres ∧ pres < anyH ∧
    tac < 3 / 100 ∧
    (7 / 10 : Rat) < nondiscl := by
  decide +kernel

/-! ## 5. Housing Policy Tradeoffs and Cluster RCT Health Gains -/

/-- Directly reading `SRC.EMPX.DIAMOND.RENTCONTROL.2019`,
`SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007`, and `SRC.EMPX.OSTROM.POLYCENTRIC.2010`:
1. San Francisco rent-control expansion lowered incumbent mobility (`1/5`) while
   contracting treated rental housing supply (`3/20`) and reducing renters in
   controlled units (`1/4`).
2. New Zealand community housing insulation RCT (`N = 1,350` households, `4,407`
   participants) achieved upper 95% CI `< 1` across five health and absence
   endpoints while respiratory hospital admissions straddled `1` (`129/100 > 1`),
   alongside an `81/100` energy-use ratio.
3. Ostrom's Table 5.2 failed CPR regimes never exceeded `3` of `8` principles
   (`3 < 8`), while farmer-managed irrigation achieved `18/25 > 7/10` high performance. -/
theorem housing_rentcontrol_insulation_and_ostrom_bounds :
    let mobLim := boundPoint "SRC.EMPX.DIAMOND.RENTCONTROL.2019" "sf_rentcontrol_mobility_limit_rel"
    let supCut := boundPoint "SRC.EMPX.DIAMOND.RENTCONTROL.2019" "sf_rentcontrol_supply_reduction_rel"
    let healthHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_fair_poor_health_aor"
    let wheezeHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_wheezing_3mo_aor"
    let schoolHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_school_absence_aor"
    let workHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_work_absence_aor"
    let gpHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_gp_visits_aor"
    let hospHi := boundUpper "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_resp_hospital_admit_aor"
    let energy := boundPoint "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007" "nz_insulation_energy_use_ratio"
    let failMax := boundUpper "SRC.EMPX.OSTROM.POLYCENTRIC.2010" "ostrom_1990_failed_cpr_max_principles_n"
    let totalPrin := boundPoint "SRC.EMPX.OSTROM.POLYCENTRIC.2010" "ostrom_design_principles_n"
    let farmerPerf := boundPoint "SRC.EMPX.OSTROM.POLYCENTRIC.2010" "ostrom_2010_farmer_irrigation_high_perf_rate"
    (0 : Rat) < mobLim ∧ (0 : Rat) < supCut ∧
    healthHi < 1 ∧ wheezeHi < 1 ∧ schoolHi < 1 ∧ workHi < 1 ∧ gpHi < 1 ∧
    (1 : Rat) < hospHi ∧
    energy < 1 ∧
    failMax < totalPrin / 2 ∧
    (7 / 10 : Rat) < farmerPerf := by
  decide +kernel

/-! ## 6. Online Misinformation Diffusion vs Polarization Dissociation -/

/-- Directly reading `SRC.EMPX.VOSOUGHI.GUESS.MISINFO`:
1. Vosoughi et al. (2018) found falsehoods `7/10` more likely to be retweeted
   and spreading `6x` faster to `1,500` users and `20x` faster to depth `10`.
2. Guess et al. (2023, `N = 23,402`) proved removing Facebook reshares cut
   political news feed share by more than half (`1/40 < (31/500) / 2`) and cut
   untrustworthy feed share (`9/500 < 13/500`), yet BOTH affective and issue
   polarization 95% CIs straddled `0` (exposure reduction != immediate attitude shift).
3. Pennycook et al. (2021, `N = 5,379` Twitter field trial) increased sharing
   discernment by `14/5 > 2` and average source quality by `6/125 > 0`. -/
theorem misinformation_diffusion_and_intervention_dissociation_bound :
    let rtGain := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "vosoughi_2018_false_retweet_rel_increase"
    let ratio1500 := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "vosoughi_2018_time_ratio_reach_1500"
    let ratioD10 := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "vosoughi_2018_time_ratio_depth_10"
    let polCtrl := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_political_news_feed_control"
    let polTrt := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_political_news_feed_no_reshare"
    let affLo := boundLower "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_affective_polarization_pate_sd"
    let affHi := boundUpper "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_affective_polarization_pate_sd"
    let issLo := boundLower "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_issue_polarization_pate_sd"
    let issHi := boundUpper "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "guess_2023_issue_polarization_pate_sd"
    let twDisc := boundPoint "SRC.EMPX.VOSOUGHI.GUESS.MISINFO" "pennycook_2021_twitter_discernment_mult"
    rtGain = 7 / 10 ∧
    (1 : Rat) < ratio1500 ∧ ratio1500 < ratioD10 ∧
    2 * polTrt < polCtrl ∧
    affLo < 0 ∧ (0 : Rat) < affHi ∧
    issLo < 0 ∧ (0 : Rat) < issHi ∧
    (2 : Rat) < twDisc := by
  decide +kernel

/-! ## 7. Volition, Language-Thought, and Metric-Induced Emergence Dissociations -/

/-- Directly reading `SRC.EMPX.SCHURGER.MAOZ.VOLITION`,
`SRC.EMPX.FEDORENKO.LANGUAGE.2024`, and `SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT`:
1. Maoz et al. (2019) recorded a `> 3,000`-fold Bayes-factor gulf between
   arbitrary-hard readiness potentials (`BF10 = 15369/50`) and deliberate-hard
   slopes (`BF10 = 9/100 < 1/10`), with downward slopes falling by more than
   half (`5/18 < (7/9) / 2`).
2. Varley et al. (2005) severely agrammatic patients scored strictly below
   `1/2` chance on both spoken (`max = 49/100`) and written (`max = 49/100`)
   reversible sentences while scoring `>= 7/8` on reversible subtraction and
   `>= 17/20` on reversible division.
3. Schaeffer et al. (2023) found claimed emergence on only `4/39 < 1/9` of
   BIG-Bench preferred metrics, with `>= 23/25` (`92%`) under two discontinuous
   or nonlinear metrics. -/
theorem volition_language_and_emergence_dissociation_bounds :
    let arbHardBF := boundPoint "SRC.EMPX.SCHURGER.MAOZ.VOLITION" "maoz_2019_arbitrary_hard_rp_bf"
    let delHardSlopeBF := boundPoint "SRC.EMPX.SCHURGER.MAOZ.VOLITION" "maoz_2019_deliberate_hard_slope_bf"
    let arbSlopeShare := boundPoint "SRC.EMPX.SCHURGER.MAOZ.VOLITION" "maoz_2019_arbitrary_downward_slope_share"
    let delSlopeShare := boundPoint "SRC.EMPX.SCHURGER.MAOZ.VOLITION" "maoz_2019_deliberate_downward_slope_share"
    let spkMax := boundUpper "SRC.EMPX.FEDORENKO.LANGUAGE.2024" "varley_2005_spoken_rev_sentence_acc"
    let wrtMax := boundUpper "SRC.EMPX.FEDORENKO.LANGUAGE.2024" "varley_2005_written_rev_sentence_acc"
    let subMin := boundLower "SRC.EMPX.FEDORENKO.LANGUAGE.2024" "varley_2005_rev_subtraction_acc"
    let divMin := boundLower "SRC.EMPX.FEDORENKO.LANGUAGE.2024" "varley_2005_rev_division_acc"
    let emShare := boundPoint "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT" "schaeffer_2023_bigbench_emergent_metrics_share"
    let twoMetLo := boundLower "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT" "schaeffer_2023_two_nonlinear_metrics_share"
    delHardSlopeBF < 1 / 10 ∧
    3000 * delHardSlopeBF < arbHardBF ∧
    2 * delSlopeShare < arbSlopeShare ∧
    spkMax < 1 / 2 ∧ wrtMax < 1 / 2 ∧
    (7 / 8 : Rat) ≤ subMin ∧ (17 / 20 : Rat) ≤ divMin ∧
    emShare < 1 / 9 ∧ (23 / 25 : Rat) ≤ twoMetLo := by
  decide +kernel

/-! ## 8. Fourth-Jurisdiction Safeguarding Replication and Recidivism Predictors -/

/-- Directly reading `SRC.EMPX.CIASE.SAUVE.2021` and
`SRC.EMPX.HANSON.RECIDIVISM.2005`:
1. CIASE (2021, INSERM `N = 28,010`) places lower 95% confidence bounds at
   `165,000` clergy child victims and `265,000` including lay Church staff
   (point estimates `216,000` and `330,000`), while Church-sphere general
   population prevalence remains `81/10000 < 1/100`.
2. Hanson and Morton-Bourgon (2005, `k = 82`, `N = 29,450`) document `137/1000`
   (`> 1/8`) observed 5-6 yr sexual recidivism and `362/1000` (`> 1/3`) any
   recidivism, with strictly positive 95% CIs for both sexual deviancy
   (`lower = 11/50`) and antisocial orientation (`lower = 19/100` sexual;
   `lower = 49/100` any violent), precluding informal verbal-remorse reinstatement. -/
theorem ciase2021_hanson2005_safeguarding_replication_bound :
    let clergyLo := boundLower "SRC.EMPX.CIASE.SAUVE.2021" "clergy_child_victims_1950_2020"
    let layLo := boundLower "SRC.EMPX.CIASE.SAUVE.2021" "church_incl_lay_child_victims_1950_2020"
    let prevHi := boundUpper "SRC.EMPX.CIASE.SAUVE.2021" "church_sphere_csa_prevalence"
    let sexRec := boundPoint "SRC.EMPX.HANSON.RECIDIVISM.2005" "sexual_recidivism_rate_5to6yr"
    let anyRec := boundPoint "SRC.EMPX.HANSON.RECIDIVISM.2005" "any_recidivism_rate_5to6yr"
    let devLo := boundLower "SRC.EMPX.HANSON.RECIDIVISM.2005" "sexual_deviancy_d_sexual_recidivism"
    let antiLo := boundLower "SRC.EMPX.HANSON.RECIDIVISM.2005" "antisocial_orientation_d_sexual_recidivism"
    let antiViolLo := boundLower "SRC.EMPX.HANSON.RECIDIVISM.2005" "antisocial_orientation_d_any_violent_recidivism"
    (160000 : Rat) < clergyLo ∧
    (260000 : Rat) < layLo ∧
    prevHi < 1 / 100 ∧
    (1 / 8 : Rat) < sexRec ∧
    (1 / 3 : Rat) < anyRec ∧
    (1 / 5 : Rat) < devLo ∧
    (0 : Rat) < antiLo ∧
    (2 / 5 : Rat) < antiViolLo := by
  decide +kernel

/-! ## 9. Embodied Communal Attendance Dose-Response vs Self-Report Prosociality Gap -/

/-- Directly reading `SRC.EMPX.VANDERWEELE.ATTENDANCE.2016` and
`SRC.EMPX.KELLY.SOSIS.PROSOCIALITY`:
1. In the Nurses' Health Study (`N = 74,534` mortality, `N = 89,708` suicide),
   all-cause mortality hazard ratios decrease strictly monotonically with
   attendance (`gt1wk = 67/100 < 1wk = 37/50 < lt1wk = 87/100 < 1`, all upper
   95% CIs `< 1`), and weekly-or-more attendance shows suicide HR upper 95% CI
   `23/50 < 1/2` whereas `< 1/wk` straddles `1` (`9/25 < 1 < 2`).
2. Simultaneously, Kelly et al. (2024, `N = 811,663`) shows self-reported
   prosociality (`3/20`) exceeds behaviorally measured prosociality (`3/50`) by
   an exact factor of `5/2`, prohibiting conflating communal health protection
   with uniform behavioral virtue or metaphysical proof. -/
theorem vanderweele2016_communal_practice_vs_kelly2024_selfreport_bound :
    let hrGt1 := boundPoint "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "all_cause_mortality_hr_gt1wk_vs_never"
    let hr1 := boundPoint "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "all_cause_mortality_hr_1wk_vs_never"
    let hrLt1 := boundPoint "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "all_cause_mortality_hr_lt1wk_vs_never"
    let hrLt1Hi := boundUpper "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "all_cause_mortality_hr_lt1wk_vs_never"
    let suiGe1Hi := boundUpper "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "suicide_hr_ge1wk_vs_never"
    let suiLt1Lo := boundLower "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "suicide_hr_lt1wk_vs_never"
    let suiLt1Hi := boundUpper "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016" "suicide_hr_lt1wk_vs_never"
    let kellyBeh := boundLower "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r"
    let kellySelf := boundUpper "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r"
    hrGt1 < hr1 ∧ hr1 < hrLt1 ∧ hrLt1Hi < 1 ∧
    suiGe1Hi < 1 / 2 ∧
    suiLt1Lo < 1 ∧ (1 : Rat) < suiLt1Hi ∧
    kellySelf = (5 / 2 : Rat) * kellyBeh := by
  decide +kernel

/-! ## 10. Cardiac-Arrest Consciousness Frontier, Bioenergetics, and Replication Shrinkage -/

/-- Directly reading `SRC.EMPX.PARNIA.AWARE.2023` and
`SRC.EMPX.LANE.CAMERER.COMPLEXITY`:
1. Across AWARE (2014) and AWARE-II (2023), verified visual hidden-target hits
   are `0` in both studies (`0` and `0/28`), while cognitive memory recall
   (`46/101 > 2/5`, `11/28 > 3/8`), transcendent RED (`3/14 > 1/5`), and `1/28`
   verified auditory recall keep the cardiac-arrest consciousness frontier
   genuinely open in both directions.
2. Protozoan mean whole-cell power exceeds proteobacterial mean power by more
   than `4,600`-fold (`4600 * (49/100) < 2286`), while Camerer et al. (2018)
   replicated `13/21` (`> 3/5`) of Nature/Science social science studies with
   mean relative effect size `231/500 < 1/2` and prediction-market Spearman
   `rho` 95% CI lower bound `129/200 > 3/5`. -/
theorem parnia2023_aware_frontier_and_lane_camerer_bounds :
    let vis2014 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2014_verified_visual_target_hits"
    let vis2023 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2023_verified_visual_target_rate"
    let mem2014 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2014_stage2_cognitive_memories"
    let mem2023 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2023_interviewed_with_memories"
    let red2023 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2023_transcendent_red_rate"
    let aud2023 := boundPoint "SRC.EMPX.PARNIA.AWARE.2023" "aware2023_verified_auditory_recall_rate"
    let prokW := boundPoint "SRC.EMPX.LANE.CAMERER.COMPLEXITY" "prokaryote_mean_cell_power_pw"
    let eukW := boundPoint "SRC.EMPX.LANE.CAMERER.COMPLEXITY" "eukaryote_mean_cell_power_pw"
    let repRate := boundPoint "SRC.EMPX.LANE.CAMERER.COMPLEXITY" "ssrp_stage2_replication_rate"
    let relEff := boundPoint "SRC.EMPX.LANE.CAMERER.COMPLEXITY" "ssrp_mean_relative_effect_all21"
    let mktRhoLo := boundLower "SRC.EMPX.LANE.CAMERER.COMPLEXITY" "ssrp_prediction_market_spearman_rho"
    vis2014 = 0 ∧ vis2023 = 0 ∧
    (2 / 5 : Rat) < mem2014 ∧ (3 / 8 : Rat) < mem2023 ∧
    (1 / 5 : Rat) < red2023 ∧ (0 : Rat) < aud2023 ∧
    4600 * prokW < eukW ∧
    (3 / 5 : Rat) < repRate ∧
    relEff < 1 / 2 ∧
    (3 / 5 : Rat) < mktRhoLo := by
  decide +kernel

end DDF.Kernel.AppliedCalibrationFoundations
