import DDF.Sources.Schema

/-!
# Published Empirical Calibration Tables Registry

Standalone, book-independent registry of primary published empirical tables and
quantitative breakdowns entering the DDF formal kernel across four domains,
strictly disjoint from `DDF.Sources.Empirical` (`SRC.EMP.*`) and
`DDF.Sources.EmpiricalExtended` (`SRC.EMPX.*`):
1. Cosmological distance-ladder Hubble constant calibration tables (SH0ES 2022
   baseline HST Cepheid/SNe Ia calibration and Chicago-Carnegie Hubble Program
   2024/2025 JWST+HST TRGB, JAGB, and Cepheid probe comparisons).
2. Cognitive-science retrieval-practice, distributed-practice, and educational
   technique utility syntheses (Roediger & Karpicke 2006 dual-horizon testing
   experiments, Cepeda et al. 2006 verbal-recall spacing meta-analysis, and
   Dunlosky et al. 2013 ten-technique utility classification).
3. Multiscale aging and intrinsic-capacity epidemiology (Cao et al. 2024
   systematic review and random-effects meta-analysis of WHO ICOPE intrinsic
   capacity decline among community-dwelling older adults).
4. Clinical safeguarding and covert-consciousness subgroup breakdowns
   (Australian Royal Commission 2017 Final Report disclosure-delay and
   religious-institution private-session tables, and Bodien et al. 2024 NEJM
   disorder-of-consciousness behavioral subgroup and dual-modality fMRI+EEG
   detection tables).

Raw published source tables (`empiricalPublishedSources`, prefix `SRC.EMPP.*`)
are separated from contested or parameter-binding formal interpretations via
multi-sided `ReadingOption` bridges (`empiricalPublishedReadings`, prefix
`R.EMPP.*`).
-/

namespace DDF.Sources

/-- Registry of 8 citation-verified primary empirical source tables
(`SRC.EMPP.*`) with exact published citations, identifiers, study designs,
scopes, and kernel-checked `RationalInterval` bounds. -/
def empiricalPublishedSources : List SourceRecord :=
  [ -- ========================================================================
    -- 1. Cosmology: Local Hubble Constant Calibration Probes (2)
    -- ========================================================================
    { id := "SRC.EMPP.RIESS.SHOES.2022"
      title := "SH0ES 2022 HST Cepheid and Type Ia Supernova Hubble Constant Calibration"
      payload := .empirical
        { citation := "Riess, A. G., et al. (SH0ES Team) (2022), A Comprehensive Measurement of the Local Value of the Hubble Constant with 1 km s^-1 Mpc^-1 Uncertainty from the Hubble Space Telescope and the SH0ES Team, The Astrophysical Journal Letters 934(1), L7"
          identifier := "DOI:10.3847/2041-8213/ac5c5b"
          studyDesign := "Three-rung local distance-ladder calibration combining geometric anchors, HST Cepheid photometry, and Hubble-flow Type Ia supernovae"
          sampleOrScope := "42 Type Ia supernovae in 37 Cepheid host galaxies (40 at z < 0.011 plus 2 farther away), with 3 geometric anchors and 277 Hubble-flow supernovae at 0.0233 < z < 0.15"
          quantitativeBounds :=
            [ ("shoes_2022_baseline_h0_km_s_mpc",
                { lower := 7200 / 100
                  point := some (7304 / 100)
                  upper := 7408 / 100
                  unit := "km/s/Mpc (73.04 +/- 1.04 total uncertainty, 1-sigma interval [72.00, 74.08])" })
            , ("shoes_2022_calibrator_sne_ia_count",
                { lower := 42
                  point := some 42
                  upper := 42
                  unit := "Type Ia supernovae in Cepheid-calibrated host galaxies" })
            , ("shoes_2022_planck_tension_sigma",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "sigma discrepancy against Planck 2018 flat Lambda-CDM prediction" }) ] } }

  , { id := "SRC.EMPP.FREEDMAN.CCHP.2024"
      title := "Chicago-Carnegie Hubble Program (CCHP) JWST and HST Tri-Probe Hubble Constant Report"
      payload := .empirical
        { citation := "Freedman, W. L., Madore, B. F., Jang, I. S., Hoyt, T. J., Lee, A. J., & Owens, K. A. (2025), Status Report on the Chicago-Carnegie Hubble Program (CCHP): Measurement of the Hubble Constant Using the Hubble and James Webb Space Telescopes, The Astrophysical Journal 985, 203"
          identifier := "DOI:10.3847/1538-4357/adce78; arXiv:2408.06153v1"
          studyDesign := "Multi-probe near-infrared JWST and HST local distance-ladder cross-calibration comparing TRGB, JAGB carbon stars, and Cepheids in SN Ia host galaxies"
          sampleOrScope := "The 2025 publication (ApJ 985, 203, DOI:10.3847/1538-4357/adce78) adopts H_0 = 70.39 +/- 1.22 stat +/- 1.33 sys +/- 0.70 SN km/s/Mpc from 24 SN Ia calibrators in the combined HST+JWST TRGB fit. Its JWST-only fits give 68.81 +/- 1.79 stat +/- 1.32 sys for TRGB and 67.80 +/- 2.17 stat +/- 1.64 sys for JAGB. The JWST Cepheid estimate of 72.05 +/- 1.86 stat +/- 3.10 sys km/s/Mpc comes from the August 2024 preprint (arXiv:2408.06153v1)."
          quantitativeBounds :=
            [ ("cchp_trgb_hst_jwst_h0_stat_km_s_mpc",
                { lower := 6917 / 100
                  point := some (7039 / 100)
                  upper := 7161 / 100
                  unit := "km/s/Mpc (combined HST+JWST TRGB 70.39 +/- 1.22 stat)" })
            , ("cchp_trgb_hst_jwst_sys_halfwidth_km_s_mpc",
                { lower := 133 / 100
                  point := some (133 / 100)
                  upper := 133 / 100
                  unit := "km/s/Mpc (combined HST+JWST TRGB published systematic half-width 1.33)" })
            , ("cchp_trgb_hst_jwst_calibrators_n",
                { lower := 24
                  point := some 24
                  upper := 24
                  unit := "SN Ia calibrators in combined HST+JWST TRGB sample" })
            , ("cchp_trgb_jwst_h0_stat_km_s_mpc",
                { lower := 6702 / 100
                  point := some (6881 / 100)
                  upper := 7060 / 100
                  unit := "km/s/Mpc (JWST-only TRGB 68.81 +/- 1.79 stat)" })
            , ("cchp_trgb_jwst_sys_halfwidth_km_s_mpc",
                { lower := 132 / 100
                  point := some (132 / 100)
                  upper := 132 / 100
                  unit := "km/s/Mpc (JWST-only TRGB published systematic half-width 1.32)" })
            , ("cchp_jagb_jwst_h0_stat_km_s_mpc",
                { lower := 6563 / 100
                  point := some (6780 / 100)
                  upper := 6997 / 100
                  unit := "km/s/Mpc (JWST-only JAGB 67.80 +/- 2.17 stat)" })
            , ("cchp_jagb_jwst_sys_halfwidth_km_s_mpc",
                { lower := 164 / 100
                  point := some (164 / 100)
                  upper := 164 / 100
                  unit := "km/s/Mpc (JWST-only JAGB published systematic half-width 1.64)" })
            , ("cchp_cepheids_jwst_h0_stat_km_s_mpc",
                { lower := 7019 / 100
                  point := some (7205 / 100)
                  upper := 7391 / 100
                  unit := "km/s/Mpc (CCHP JWST Cepheids 72.05 +/- 1.86 stat)" })
            , ("cchp_cepheids_jwst_sys_halfwidth_km_s_mpc",
                { lower := 310 / 100
                  point := some (310 / 100)
                  upper := 310 / 100
                  unit := "km/s/Mpc (CCHP JWST Cepheids published systematic half-width 3.10)" })
            , ("cchp_trgb_hst_jwst_sn_halfwidth_km_s_mpc",
                { lower := 70 / 100
                  point := some (70 / 100)
                  upper := 70 / 100
                  unit := "km/s/Mpc (supernova uncertainty on the 2025 HST+JWST TRGB fit with 24 SN Ia calibrators)" }) ] } }

    -- ========================================================================
    -- 2. Cognitive Science and Pedagogy: Testing, Spacing, and Utility (3)
    -- ========================================================================
  , { id := "SRC.EMPP.ROEDIGER.KARPICKE.2006"
      title := "Roediger and Karpicke (2006) Dual-Horizon Test-Enhanced Learning Experiments"
      payload := .empirical
        { citation := "Roediger, H. L., III, & Karpicke, J. D. (2006), Test-Enhanced Learning: Taking Memory Tests Improves Long-Term Retention, Psychological Science 17(3), 249-255"
          identifier := "DOI:10.1111/j.1467-9280.2006.01693.x"
          studyDesign := "Two controlled laboratory factorial experiments comparing repeated study against free-recall testing without feedback across short (5-minute) and delayed (2-day, 1-week) retention intervals"
          sampleOrScope := "Experiment 1 (N = 120; SS vs ST across 5-min, 2-day, and 1-week delays) and Experiment 2 (N = 180; SSSS, SSST, and STTT across 5-min and 1-week delays) measuring proportion of prose idea units recalled"
          quantitativeBounds :=
            [ ("exp1_participants_n",
                { lower := 120
                  point := some 120
                  upper := 120
                  unit := "undergraduate participants in Experiment 1" })
            , ("exp1_ss_5min_recall",
                { lower := 81 / 100
                  point := some (81 / 100)
                  upper := 81 / 100
                  unit := "proportion recalled (Exp 1 Study-Study at 5-minute delay, 81%)" })
            , ("exp1_st_5min_recall",
                { lower := 75 / 100
                  point := some (75 / 100)
                  upper := 75 / 100
                  unit := "proportion recalled (Exp 1 Study-Test at 5-minute delay, 75%)" })
            , ("exp1_ss_2day_recall",
                { lower := 54 / 100
                  point := some (54 / 100)
                  upper := 54 / 100
                  unit := "proportion recalled (Exp 1 Study-Study at 2-day delay, 54%)" })
            , ("exp1_st_2day_recall",
                { lower := 68 / 100
                  point := some (68 / 100)
                  upper := 68 / 100
                  unit := "proportion recalled (Exp 1 Study-Test at 2-day delay, 68%)" })
            , ("exp1_ss_1week_recall",
                { lower := 42 / 100
                  point := some (42 / 100)
                  upper := 42 / 100
                  unit := "proportion recalled (Exp 1 Study-Study at 1-week delay, 42%)" })
            , ("exp1_st_1week_recall",
                { lower := 56 / 100
                  point := some (56 / 100)
                  upper := 56 / 100
                  unit := "proportion recalled (Exp 1 Study-Test at 1-week delay, 56%)" })
            , ("exp2_participants_n",
                { lower := 180
                  point := some 180
                  upper := 180
                  unit := "undergraduate participants in Experiment 2" })
            , ("exp2_ssss_5min_recall",
                { lower := 83 / 100
                  point := some (83 / 100)
                  upper := 83 / 100
                  unit := "proportion recalled (Exp 2 SSSS at 5-minute delay, 83%)" })
            , ("exp2_ssst_5min_recall",
                { lower := 78 / 100
                  point := some (78 / 100)
                  upper := 78 / 100
                  unit := "proportion recalled (Exp 2 SSST at 5-minute delay, 78%)" })
            , ("exp2_sttt_5min_recall",
                { lower := 71 / 100
                  point := some (71 / 100)
                  upper := 71 / 100
                  unit := "proportion recalled (Exp 2 STTT at 5-minute delay, 71%)" })
            , ("exp2_ssss_1week_recall",
                { lower := 40 / 100
                  point := some (40 / 100)
                  upper := 40 / 100
                  unit := "proportion recalled (Exp 2 SSSS at 1-week delay, 40%)" })
            , ("exp2_ssst_1week_recall",
                { lower := 56 / 100
                  point := some (56 / 100)
                  upper := 56 / 100
                  unit := "proportion recalled (Exp 2 SSST at 1-week delay, 56%)" })
            , ("exp2_sttt_1week_recall",
                { lower := 61 / 100
                  point := some (61 / 100)
                  upper := 61 / 100
                  unit := "proportion recalled (Exp 2 STTT at 1-week delay, 61%)" }) ] } }

  , { id := "SRC.EMPP.CEPEDA.SPACING.2006"
      title := "Cepeda et al. (2006) Meta-Analysis of Distributed Practice in Verbal Recall Tasks"
      payload := .empirical
        { citation := "Cepeda, N. J., Pashler, H., Vul, E., Wixted, J. T., & Rohrer, D. (2006), Distributed Practice in Verbal Recall Tasks: A Review and Quantitative Synthesis, Psychological Bulletin 132(3), 354-380"
          identifier := "DOI:10.1037/0033-2909.132.3.354"
          studyDesign := "Comprehensive quantitative literature review and meta-analysis of spacing, lag, and retention-interval interactions in verbal memory tasks"
          sampleOrScope := "839 assessments of distributed practice across 317 experiments in 184 articles (>14,000 participants); in 259 of 271 direct equal-time spacing-vs-massing comparisons spaced study outperformed massed study (mean recall 47% vs 37%)"
          quantitativeBounds :=
            [ ("cepeda_articles_n",
                { lower := 184
                  point := some 184
                  upper := 184
                  unit := "published articles reviewed" })
            , ("cepeda_experiments_n",
                { lower := 317
                  point := some 317
                  upper := 317
                  unit := "experiments included in quantitative synthesis" })
            , ("cepeda_assessments_n",
                { lower := 839
                  point := some 839
                  upper := 839
                  unit := "distributed-practice assessments analyzed" })
            , ("cepeda_spaced_vs_massed_comparisons_n",
                { lower := 271
                  point := some 271
                  upper := 271
                  unit := "direct equal-time spaced-vs-massed comparisons" })
            , ("cepeda_spaced_outperformed_massed_n",
                { lower := 259
                  point := some 259
                  upper := 259
                  unit := "comparisons favoring spaced over massed practice (259 of 271)" })
            , ("cepeda_massed_mean_recall",
                { lower := 37 / 100
                  point := some (37 / 100)
                  upper := 37 / 100
                  unit := "mean proportion recalled after massed study (37%)" })
            , ("cepeda_spaced_mean_recall",
                { lower := 47 / 100
                  point := some (47 / 100)
                  upper := 47 / 100
                  unit := "mean proportion recalled after spaced study (47%)" }) ] } }

  , { id := "SRC.EMPP.DUNLOSKY.2013"
      title := "Dunlosky et al. (2013) Utility Evaluation of Ten Student Learning Techniques"
      payload := .empirical
        { citation := "Dunlosky, J., Rawson, K. A., Marsh, E. J., Nathan, M. J., & Willingham, D. T. (2013), Improving Students' Learning With Effective Learning Techniques: Promising Directions From Cognitive and Educational Psychology, Psychological Science in the Public Interest 14(1), 4-58"
          identifier := "DOI:10.1177/1529100612453266"
          studyDesign := "Systematic cognitive and educational psychology evidence synthesis rating learning techniques across learner profiles, materials, criterion tasks, and retention intervals"
          sampleOrScope := "10 widely used learning techniques partitioned into 2 high-utility (practice testing, distributed practice), 3 moderate-utility (elaborative interrogation, self-explanation, interleaved practice), and 5 low-utility (summarization, highlighting, keyword mnemonic, text imagery, rereading)"
          quantitativeBounds :=
            [ ("dunlosky_total_techniques_n",
                { lower := 10
                  point := some 10
                  upper := 10
                  unit := "evaluated learning techniques" })
            , ("dunlosky_high_utility_count",
                { lower := 2
                  point := some 2
                  upper := 2
                  unit := "high-utility techniques (practice testing, distributed practice)" })
            , ("dunlosky_moderate_utility_count",
                { lower := 3
                  point := some 3
                  upper := 3
                  unit := "moderate-utility techniques (elaborative interrogation, self-explanation, interleaved practice)" })
            , ("dunlosky_low_utility_count",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "low-utility techniques (summarization, highlighting, keyword mnemonic, text imagery, rereading)" })
            , ("dunlosky_high_utility_share",
                { lower := 2 / 10
                  point := some (2 / 10)
                  upper := 2 / 10
                  unit := "proportion rated high utility (2/10)" })
            , ("dunlosky_moderate_utility_share",
                { lower := 3 / 10
                  point := some (3 / 10)
                  upper := 3 / 10
                  unit := "proportion rated moderate utility (3/10)" })
            , ("dunlosky_low_utility_share",
                { lower := 5 / 10
                  point := some (5 / 10)
                  upper := 5 / 10
                  unit := "proportion rated low utility (5/10)" }) ] } }

    -- ========================================================================
    -- 3. Multiscale Aging: WHO ICOPE Intrinsic Capacity Epidemiology (1)
    -- ========================================================================
  , { id := "SRC.EMPP.WHO.ICOPE.AGING.2024"
      title := "Cao et al. (2024) Meta-Analysis of WHO ICOPE Intrinsic Capacity Decline in Older Adults"
      payload := .empirical
        { citation := "Cao, X., Yi, X., Chen, H., Tian, Y., Li, S., & Zhou, J. (2024), Prevalence of intrinsic capacity decline among community-dwelling older adults: a systematic review and meta-analysis, Aging Clinical and Experimental Research 36, 157"
          identifier := "DOI:10.1007/s40520-024-02816-5"
          studyDesign := "Systematic review and random-effects meta-analysis of community-based cohorts assessed across the five WHO ICOPE intrinsic capacity domains"
          sampleOrScope := "15 studies encompassing 33,070 community-dwelling older adults assessed across 5 WHO ICOPE domains (locomotion, cognition, vitality, psychological, sensory): pooled IC decline prevalence 67.8% (95% CI 57.0%-78.5%; China 66.0% [53.2%-78.9%], non-China 73.0% [59.8%-86.3%])"
          quantitativeBounds :=
            [ ("who_icope_core_domains_n",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "WHO ICOPE domains (locomotion, cognition, vitality, psychological, sensory)" })
            , ("cao_2024_included_studies_n",
                { lower := 15
                  point := some 15
                  upper := 15
                  unit := "community-dwelling older-adult studies pooled" })
            , ("cao_2024_total_participants_n",
                { lower := 33070
                  point := some 33070
                  upper := 33070
                  unit := "community-dwelling older-adult participants" })
            , ("cao_2024_pooled_ic_decline_prevalence_95ci",
                { lower := 570 / 1000
                  point := some (678 / 1000)
                  upper := 785 / 1000
                  unit := "proportion with >=1 ICOPE domain decline (67.8%, 95% CI [57.0%, 78.5%])" })
            , ("cao_2024_china_ic_decline_prevalence_95ci",
                { lower := 532 / 1000
                  point := some (660 / 1000)
                  upper := 789 / 1000
                  unit := "proportion in China studies (66.0%, 95% CI [53.2%, 78.9%])" })
            , ("cao_2024_non_china_ic_decline_prevalence_95ci",
                { lower := 598 / 1000
                  point := some (730 / 1000)
                  upper := 863 / 1000
                  unit := "proportion in non-China studies (73.0%, 95% CI [59.8%, 86.3%])" }) ] } }

    -- ========================================================================
    -- 4. Safeguarding and Clinical Covert-Consciousness Subgroups (2)
    -- ========================================================================
  , { id := "SRC.EMPP.AURC.DISCLOSURE.2017"
      title := "Australian Royal Commission (2017) Disclosure Latency, Gender, and Institutional Share Tables"
      payload := .empirical
        { citation := "Australian Royal Commission into Institutional Responses to Child Sexual Abuse (2017), Final Report: Volume 4 (Identifying and Disclosing Child Sexual Abuse) and Volume 5 (Private Sessions), Commonwealth of Australia"
          identifier := "AU-RCIRCSA-2017-V4-V5"
          studyDesign := "National statutory public inquiry synthesizing confidential private-session survivor testimonies on disclosure delay, gender stratification, and institutional management type"
          sampleOrScope := "Final compilation: 8,013 total private sessions involving 7,981 survivors (58.1% religious institutions). 31 May 2017 snapshot (Vol. 5 Table N.22): 6,875 survivors (3,511 adult first disclosure, 2,601 child, 763 unknown; 6,112 known-age denominator -> 57.4% adult vs 42.6% child; 4,029/6,875 = 58.6% religious institutions). Pre-July-2016 delay subsample: 4,817 sessions (mean 23.9 yr, male 25.6 yr, female 20.6 yr; later collection recorded delay only for adult first disclosures). May 2017 and final religious-institution shares are separate dated compilations, not endpoints of one single-sample bound"
          quantitativeBounds :=
            [ ("aurc_mean_disclosure_delay_years",
                { lower := 239 / 10
                  point := some (239 / 10)
                  upper := 239 / 10
                  unit := "years (overall mean disclosure latency across n = 4,817 pre-July-2016 sessions)" })
            , ("aurc_male_mean_disclosure_delay_years",
                { lower := 256 / 10
                  point := some (256 / 10)
                  upper := 256 / 10
                  unit := "years (male survivor mean disclosure latency, pre-July-2016 n = 4,817 subsample, Final Report Vol. 4)" })
            , ("aurc_female_mean_disclosure_delay_years",
                { lower := 206 / 10
                  point := some (206 / 10)
                  upper := 206 / 10
                  unit := "years (female survivor mean disclosure latency, pre-July-2016 n = 4,817 subsample, Final Report Vol. 4)" })
            , ("aurc_disclosure_delay_sample_n",
                { lower := 4817
                  point := some 4817
                  upper := 4817
                  unit := "private sessions providing disclosure-latency data (prior to July 2016; later collection recorded delay only for adult first disclosures)" })
            , ("aurc_private_sessions_total_n",
                { lower := 8013
                  point := some 8013
                  upper := 8013
                  unit := "total private sessions conducted by inquiry conclusion (involving 7,981 survivors)" })
            , ("aurc_final_survivors_n",
                { lower := 7981
                  point := some 7981
                  upper := 7981
                  unit := "distinct survivors heard across all 8,013 final private sessions" })
            , ("aurc_private_sessions_may2017_survivors_n",
                { lower := 6875
                  point := some 6875
                  upper := 6875
                  unit := "private-session survivors as of 31 May 2017 data cutoff (Vol. 5 Table N.22 full series)" })
            , ("aurc_table_n22_adult_disclosure_n",
                { lower := 3511
                  point := some 3511
                  upper := 3511
                  unit := "survivors first disclosing in adulthood (Vol. 5 Table N.22, 31 May 2017 cutoff)" })
            , ("aurc_table_n22_child_disclosure_n",
                { lower := 2601
                  point := some 2601
                  upper := 2601
                  unit := "survivors first disclosing in childhood (Vol. 5 Table N.22, 31 May 2017 cutoff)" })
            , ("aurc_table_n22_unknown_age_n",
                { lower := 763
                  point := some 763
                  upper := 763
                  unit := "survivors with unknown age at first disclosure (Vol. 5 Table N.22, 31 May 2017 cutoff)" })
            , ("aurc_table_n22_known_age_n",
                { lower := 6112
                  point := some 6112
                  upper := 6112
                  unit := "survivors with known age at first disclosure (3,511 + 2,601 = 6,112, Vol. 5 Table N.22)" })
            , ("aurc_religious_institution_survivors_n",
                { lower := 4029
                  point := some 4029
                  upper := 4029
                  unit := "survivors reporting abuse in religious institutions (as of 31 May 2017)" })
            , ("aurc_religious_institution_share",
                { lower := 581 / 1000
                  point := some (4029 / 6875)
                  upper := 4029 / 6875
                  unit := "legacy combined span across two dated compilations (58.1% final compilation; 4,029/6,875 = 58.6% May 2017 cutoff; see separate dated bounds aurc_may2017_religious_institution_share and aurc_final_religious_institution_share)" })
            , ("aurc_may2017_religious_institution_share",
                { lower := 4029 / 6875
                  point := some (4029 / 6875)
                  upper := 4029 / 6875
                  unit := "dated 31 May 2017 proportion reporting religious institutions (4,029/6,875 = 58.6%; separate dated record from final 58.1%)" })
            , ("aurc_final_religious_institution_share",
                { lower := 581 / 1000
                  point := some (581 / 1000)
                  upper := 581 / 1000
                  unit := "dated final-compilation proportion reporting religious institutions (58.1% across 8,013 sessions / 7,981 survivors; separate dated record from May 2017 4,029/6,875)" })
            , ("aurc_disclosed_as_child_share",
                { lower := 426 / 1000
                  point := some (426 / 1000)
                  upper := 426 / 1000
                  unit := "rounded known-age proportion disclosing during childhood (2,601/6,112 -> 42.6%; excludes 763 unknown)" })
            , ("aurc_disclosed_in_adulthood_share",
                { lower := 574 / 1000
                  point := some (574 / 1000)
                  upper := 574 / 1000
                  unit := "rounded known-age proportion first disclosing in adulthood (3,511/6,112 -> 57.4%; sharp full-series interval [3511/6875, 4274/6875])" }) ] } }

  , { id := "SRC.EMPP.BODIEN.SUBGROUPS.2024"
      title := "Bodien et al. (2024) NEJM Cognitive Motor Dissociation Subgroup and Modality Tables"
      payload := .empirical
        { citation := "Bodien, Y. G., Giacino, J. T., Owen, A. M., Schiff, N. D., et al. (2024), Cognitive Motor Dissociation in Disorders of Consciousness, New England Journal of Medicine 391(7), 598-608"
          identifier := "DOI:10.1056/NEJMoa2400645; PMID:39141852; PMCID:PMC7617195"
          studyDesign := "Six-center international prospective clinical cohort study stratifying covert task-based fMRI and EEG command-following by behavioral diagnosis, testing modality, etiology, and post-injury chronicity"
          sampleOrScope := "N = 353 adults (50% traumatic brain injury, median age 37.9 yr, median 7.9 mo post-injury): 241 behaviorally unresponsive (140 coma/VS with 28 CMD; 101 MCS- with 32 CMD; 79 dual fMRI+EEG with 36 CMD vs 162 single-modality with 11 fMRI-only + 13 EEG-only = 24 CMD; median post-injury time 10.7 mo CMD vs 4.3 mo non-CMD) and 112 behaviorally responsive (Table 3 modality-matched overt comparators: 25/43 dual fMRI+EEG and 18/69 single-modality, pooled 43/112)"
          quantitativeBounds :=
            [ ("bodien_total_cohort_n",
                { lower := 353
                  point := some 353
                  upper := 353
                  unit := "total severe brain-injury participants across 6 centers" })
            , ("bodien_unresponsive_cohort_n",
                { lower := 241
                  point := some 241
                  upper := 241
                  unit := "participants without observable behavioral command response" })
            , ("bodien_responsive_cohort_n",
                { lower := 112
                  point := some 112
                  upper := 112
                  unit := "participants with observable behavioral command response" })
            , ("bodien_trauma_etiology_cohort_share",
                { lower := 1 / 2
                  point := some (1 / 2)
                  upper := 1 / 2
                  unit := "proportion of full cohort with traumatic brain injury etiology (50%)" })
            , ("bodien_coma_vs_subgroup_n",
                { lower := 140
                  point := some 140
                  upper := 140
                  unit := "behaviorally unresponsive participants in coma or vegetative state" })
            , ("bodien_coma_vs_cmd_count",
                { lower := 28
                  point := some 28
                  upper := 28
                  unit := "coma or vegetative state participants with detected CMD" })
            , ("bodien_coma_vs_cmd_rate",
                { lower := 28 / 140
                  point := some (28 / 140)
                  upper := 28 / 140
                  unit := "proportion with CMD in coma/vegetative state (28/140 = 20%)" })
            , ("bodien_mcs_minus_subgroup_n",
                { lower := 101
                  point := some 101
                  upper := 101
                  unit := "behaviorally unresponsive participants in minimally conscious state minus (MCS-)" })
            , ("bodien_mcs_minus_cmd_count",
                { lower := 32
                  point := some 32
                  upper := 32
                  unit := "MCS- participants with detected CMD" })
            , ("bodien_mcs_minus_cmd_rate",
                { lower := 32 / 101
                  point := some (32 / 101)
                  upper := 32 / 101
                  unit := "proportion with CMD in MCS- (32/101 = 31.7%)" })
            , ("bodien_dual_modality_assessed_n",
                { lower := 79
                  point := some 79
                  upper := 79
                  unit := "unresponsive participants assessed with both fMRI and EEG" })
            , ("bodien_dual_modality_cmd_count",
                { lower := 36
                  point := some 36
                  upper := 36
                  unit := "CMD cases among participants assessed with both fMRI and EEG" })
            , ("bodien_dual_modality_cmd_rate",
                { lower := 36 / 79
                  point := some (36 / 79)
                  upper := 36 / 79
                  unit := "dual-modality fMRI+EEG CMD detection rate (36/79 = 45.6%)" })
            , ("bodien_single_modality_assessed_n",
                { lower := 162
                  point := some 162
                  upper := 162
                  unit := "unresponsive participants assessed with single modality (241 - 79 = 162)" })
            , ("bodien_single_modality_fmri_only_cmd_count",
                { lower := 11
                  point := some 11
                  upper := 11
                  unit := "CMD cases among participants assessed with fMRI only" })
            , ("bodien_single_modality_eeg_only_cmd_count",
                { lower := 13
                  point := some 13
                  upper := 13
                  unit := "CMD cases among participants assessed with EEG only" })
            , ("bodien_single_modality_cmd_rate",
                { lower := 24 / 162
                  point := some (24 / 162)
                  upper := 24 / 162
                  unit := "pooled single-modality CMD detection rate ((11 + 13) / 162 = 24/162 = 14.8%)" })
            , ("bodien_cmd_median_post_injury_months",
                { lower := 107 / 10
                  point := some (107 / 10)
                  upper := 107 / 10
                  unit := "months (median time from injury to CRS-R in CMD-positive participants)" })
            , ("bodien_non_cmd_median_post_injury_months",
                { lower := 43 / 10
                  point := some (43 / 10)
                  upper := 43 / 10
                  unit := "months (median time from injury to CRS-R in CMD-negative participants)" })
            , ("bodien_overt_dual_modality_assessed_n",
                { lower := 43
                  point := some 43
                  upper := 43
                  unit := "Table 3 behaviorally responsive participants assessed with both fMRI and EEG" })
            , ("bodien_overt_dual_modality_task_pos_count",
                { lower := 25
                  point := some 25
                  upper := 25
                  unit := "Table 3 task-positive cases among dual-modality responsive participants" })
            , ("bodien_overt_dual_modality_task_pos_rate",
                { lower := 25 / 43
                  point := some (25 / 43)
                  upper := 25 / 43
                  unit := "Table 3 modality-matched dual fMRI+EEG overt task-positive rate (25/43 = 58.1%)" })
            , ("bodien_overt_single_modality_assessed_n",
                { lower := 69
                  point := some 69
                  upper := 69
                  unit := "Table 3 behaviorally responsive participants assessed with a single modality (112 - 43 = 69)" })
            , ("bodien_overt_single_modality_task_pos_count",
                { lower := 18
                  point := some 18
                  upper := 18
                  unit := "Table 3 task-positive cases among single-modality responsive participants (43 - 25 = 18)" })
            , ("bodien_overt_single_modality_task_pos_rate",
                { lower := 18 / 69
                  point := some (18 / 69)
                  upper := 18 / 69
                  unit := "Table 3 modality-matched single-modality overt task-positive rate (18/69 = 26.1%)" }) ] } } ]

/-- Standalone dated source record isolating the 31 May 2017 Australian Royal Commission
private-session snapshot (Vol. 5 Table N.22: `3,511` adult, `2,601` child, `763` unknown,
`6,112` known-age, `6,875` total; religious institutions `4,029 / 6,875 = 58.6%`). Kept
separate from `aurcFinalInquiryCompilationRecord` so the two dated compilations are never
conflated as endpoints of one single-sample bound. -/
def aurcMay2017SnapshotRecord : SourceRecord :=
  { id := "SRC.EMPP.AURC.SNAPSHOT_MAY2017"
    title := "Australian Royal Commission (31 May 2017 Cutoff) Vol. 5 Table N.22 and Religious-Institution Snapshot"
    payload := .empirical
      { citation := "Australian Royal Commission into Institutional Responses to Child Sexual Abuse (2017), Final Report Volume 5 (Private Sessions), Table N.22 (p. 382 / PDF p. 390), 31 May 2017 data cutoff"
        identifier := "AU-RCIRCSA-2017-V5-MAY2017"
        studyDesign := "Dated statutory inquiry administrative snapshot as of 31 May 2017"
        sampleOrScope := "6,875 private-session survivors as of 31 May 2017: Table N.22 age at first disclosure has 3,511 adult, 2,601 child, 763 unknown (6,112 known-age; sharp full-series adult-share interval [3511/6875, 4274/6875]); 4,029/6,875 (58.6%) reported abuse in religious institutions"
        quantitativeBounds :=
          [ ("aurc_may2017_survivors_n",
              { lower := 6875, point := some 6875, upper := 6875
                unit := "private-session survivors as of 31 May 2017" })
          , ("aurc_may2017_table_n22_adult_n",
              { lower := 3511, point := some 3511, upper := 3511
                unit := "adult first disclosures (Table N.22)" })
          , ("aurc_may2017_table_n22_child_n",
              { lower := 2601, point := some 2601, upper := 2601
                unit := "childhood first disclosures (Table N.22)" })
          , ("aurc_may2017_table_n22_unknown_n",
              { lower := 763, point := some 763, upper := 763
                unit := "unknown age at first disclosure (Table N.22)" })
          , ("aurc_may2017_table_n22_known_n",
              { lower := 6112, point := some 6112, upper := 6112
                unit := "known age at first disclosure (3,511 + 2,601 = 6,112)" })
          , ("aurc_may2017_adult_share_manski_interval",
              { lower := 3511 / 6875, point := none, upper := 4274 / 6875
                unit := "sharp no-MAR full-series adult first-disclosure share interval [3511/6875, 4274/6875]" })
          , ("aurc_may2017_religious_institution_n",
              { lower := 4029, point := some 4029, upper := 4029
                unit := "survivors reporting religious institutions as of 31 May 2017" })
          , ("aurc_may2017_religious_institution_share",
              { lower := 4029 / 6875, point := some (4029 / 6875), upper := 4029 / 6875
                unit := "dated 31 May 2017 religious-institution share (4,029/6,875)" }) ] } }

/-- Standalone dated source record isolating the final Australian Royal Commission
inquiry compilation (`8,013` private sessions involving `7,981` survivors; `58.1%`
religious institutions) and the pre-July-2016 `4,817`-session delay subsample (`23.9` yr
overall, `25.6` yr male, `20.6` yr female; later collection recorded delay only for adult
first disclosures). -/
def aurcFinalInquiryCompilationRecord : SourceRecord :=
  { id := "SRC.EMPP.AURC.COMPILATION_FINAL2017"
    title := "Australian Royal Commission (Final Inquiry Compilation) Session, Survivor, and Religious-Institution Totals"
    payload := .empirical
      { citation := "Australian Royal Commission into Institutional Responses to Child Sexual Abuse (2017), Final Report Volume 4 and Final Inquiry Update (December 2017)"
        identifier := "AU-RCIRCSA-2017-FINAL"
        studyDesign := "Final statutory inquiry compilation across all completed private sessions"
        sampleOrScope := "8,013 total private sessions involving 7,981 survivors; 58.1% reported abuse in religious institutions in the final compilation. Separate pre-July-2016 disclosure-delay subsample of 4,817 sessions supports mean delay 23.9 yr (male 25.6 yr, female 20.6 yr); later collection recorded delay only for adult first disclosures"
        quantitativeBounds :=
          [ ("aurc_final_private_sessions_n",
              { lower := 8013, point := some 8013, upper := 8013
                unit := "total private sessions conducted by inquiry conclusion" })
          , ("aurc_final_survivors_n",
              { lower := 7981, point := some 7981, upper := 7981
                unit := "distinct survivors across all 8,013 private sessions" })
          , ("aurc_final_religious_institution_share",
              { lower := 581 / 1000, point := some (581 / 1000), upper := 581 / 1000
                unit := "dated final-compilation religious-institution share (58.1%)" })
          , ("aurc_pre_july2016_delay_sessions_n",
              { lower := 4817, point := some 4817, upper := 4817
                unit := "pre-July-2016 sessions with full delay coding (later collection recorded delay only for adult first disclosures)" }) ] } }

/-- Multi-sided interpretive readings (`R.EMPP.*`) mapping the published tables
in `empiricalPublishedSources` to formal parameters while explicitly flagging
contested interpretive boundaries. -/
def empiricalPublishedReadings : List ReadingOption :=
  [ -- 1. Cosmology Readings
    { readingId := "R.EMPP.RIESS.SHOES_5SIGMA_TENSION"
      sourceId := "SRC.EMPP.RIESS.SHOES.2022"
      label := "SH0ES 2022 Cepheid/SNe Ia ladder yields a 5-sigma gap above Planck 2018 flat Lambda-CDM"
      originalBasis := "Baseline H_0 = 73.04 +/- 1.04 km/s/Mpc across 42 calibrated SNe Ia sits >4.1 km/s/Mpc above the Planck 2018 1-sigma upper bound 67.90 km/s/Mpc"
      formalParameterTag := "cosmology.shoes_2022_h0_lower=7200/100"
      isContested := false }

  , { readingId := "R.EMPP.RIESS.NEW_PHYSICS_HYPOTHESIS"
      sourceId := "SRC.EMPP.RIESS.SHOES.2022"
      label := "Interpreting the 5-sigma SH0ES-Planck discrepancy as requiring pre-recombination new physics remains contested"
      originalBasis := "Whether the local-early gap reflects early dark energy or residual stellar/crowding distance-ladder systematics depends on independent non-Cepheid probes"
      formalParameterTag := "cosmology.hubble_tension_requires_new_physics=open"
      isContested := true }

  , { readingId := "R.EMPP.FREEDMAN.CCHP_PROBE_SPLIT"
      sourceId := "SRC.EMPP.FREEDMAN.CCHP.2024"
      label := "CCHP JWST JAGB (67.80) and TRGB (68.81 JWST; 70.39 HST+JWST) sit systematically below CCHP Cepheids (72.05)"
      originalBasis := "The 2025 report finds mean JWST TRGB and JAGB distances agree within 1%. Their Hubble constant estimates overlap Planck/DESI values, while the August 2024 v1 Cepheid estimate overlaps SH0ES 2022."
      formalParameterTag := "cosmology.cchp_jagb_point_in_early_bracket=true"
      isContested := false }

  , { readingId := "R.EMPP.FREEDMAN.LCDM_SUFFICIENCY_READING"
      sourceId := "SRC.EMPP.FREEDMAN.CCHP.2024"
      label := "CCHP argues TRGB/JAGB concordance removes the necessity for beyond-Lambda-CDM physics, which Cepheid teams contest"
      originalBasis := "Freedman et al. (2025) note overlapping uncertainties with Planck CMB under TRGB/JAGB, whereas SH0ES/H0DN analyses dispute sample selection and crowding systematics"
      formalParameterTag := "cosmology.lcdm_hubble_tension_resolved_by_systematics=contested"
      isContested := true }

    -- 2. Cognitive Science and Pedagogy Readings
  , { readingId := "R.EMPP.ROEDIGER.DUAL_HORIZON_INVERSION"
      sourceId := "SRC.EMPP.ROEDIGER.KARPICKE.2006"
      label := "Retrieval practice strictly inverts short-term restudy fluency at 2-day and 1-week retention horizons"
      originalBasis := "Exp 1 (5m: SS 81% > ST 75%; 1w: ST 56% > SS 42%) and Exp 2 (5m: SSSS 83% > SSST 78% > STTT 71%; 1w: STTT 61% > SSST 56% > SSSS 40%) witness exact order reversal"
      formalParameterTag := "pedagogy.testing_effect_dual_horizon_inversion=true"
      isContested := false }

  , { readingId := "R.EMPP.ROEDIGER.ECOLOGICAL_TRANSFER_SCOPE"
      sourceId := "SRC.EMPP.ROEDIGER.KARPICKE.2006"
      label := "Laboratory prose free-recall testing gains generalize strongly but magnitude varies across complex synthesis tasks"
      originalBasis := "No-feedback free recall of short prose passages establishes a clean mechanism, while classroom transfer depends on feedback quality and task complexity"
      formalParameterTag := "pedagogy.testing_effect_magnitude_context_dependent=true"
      isContested := true }

  , { readingId := "R.EMPP.CEPEDA.DISTRIBUTED_PRACTICE_ROBUSTNESS"
      sourceId := "SRC.EMPP.CEPEDA.SPACING.2006"
      label := "Distributed practice outperforms equal-time massed study in 259 of 271 direct comparisons (+10 percentage points)"
      originalBasis := "Across 839 assessments in 317 experiments (184 articles), spaced study averages 47% vs 37% recall and optimal inter-study gap scales with target retention interval"
      formalParameterTag := "pedagogy.spacing_win_rate=259/271"
      isContested := false }

  , { readingId := "R.EMPP.CEPEDA.OPTIMAL_LAG_NONLINEARITY"
      sourceId := "SRC.EMPP.CEPEDA.SPACING.2006"
      label := "Optimal spacing gap is non-monotonic and depends jointly on target retention horizon rather than a universal schedule"
      originalBasis := "Inter-study intervals that are too long relative to short retention tests can underperform moderate gaps, preventing a single horizon-independent rule"
      formalParameterTag := "pedagogy.spacing_optimal_isi_horizon_dependent=true"
      isContested := true }

  , { readingId := "R.EMPP.DUNLOSKY.UTILITY_PARTITION"
      sourceId := "SRC.EMPP.DUNLOSKY.2013"
      label := "Only 2 of 10 standard study techniques (practice testing, distributed practice) earn high utility while 5 of 10 rate low"
      originalBasis := "Rereading and highlighting fall into the 50% low-utility tier despite high student adoption, contrasting with the 20% high-utility retrieval and spacing core"
      formalParameterTag := "pedagogy.dunlosky_high_utility_share=2/10"
      isContested := false }

  , { readingId := "R.EMPP.DUNLOSKY.MODERATE_TECHNIQUE_SCAFFOLDING"
      sourceId := "SRC.EMPP.DUNLOSKY.2013"
      label := "Moderate-utility techniques (self-explanation, interleaving, elaborative interrogation) can match high utility in structured domains"
      originalBasis := "Utility ratings pool across heterogeneous age groups and materials; interleaved practice shows stronger gains in mathematics and category induction"
      formalParameterTag := "pedagogy.moderate_techniques_domain_elevated=true"
      isContested := true }

    -- 3. WHO ICOPE Aging Readings
  , { readingId := "R.EMPP.WHO.ICOPE_MAJORITY_DECLINE_FLOOR"
      sourceId := "SRC.EMPP.WHO.ICOPE.AGING.2024"
      label := "Over half of community-dwelling older adults exhibit intrinsic-capacity decline in >=1 WHO ICOPE domain even at the lower 95% CI"
      originalBasis := "Across 15 studies (N = 33,070), pooled prevalence is 67.8% (95% CI 57.0%-78.5%), exceeding 50% across both China (lower CI 53.2%) and non-China (lower CI 59.8%) subgroups"
      formalParameterTag := "aging.who_icope_decline_lower_95ci=570/1000"
      isContested := false }

  , { readingId := "R.EMPP.WHO.ICOPE_HETEROGENEITY_AND_SCAFFOLDING"
      sourceId := "SRC.EMPP.WHO.ICOPE.AGING.2024"
      label := "High screening prevalence reflects domain-threshold heterogeneity and motivates environmental scaffolding rather than fatalism"
      originalBasis := "Wide 95% CIs (57.0%-78.5%) reflect differing operational cutoffs across the 5 ICOPE domains, and WHO separates intrinsic capacity from environmentally scaffolded functional ability"
      formalParameterTag := "aging.icope_decline_equals_functional_loss=false"
      isContested := true }

    -- 4. Safeguarding and Clinical Covert-Consciousness Readings
  , { readingId := "R.EMPP.AURC.MULTIDECADE_DELAY_FLOOR"
      sourceId := "SRC.EMPP.AURC.DISCLOSURE.2017"
      label := "Both female (20.6 yr) and male (25.6 yr) mean disclosure latencies exceed two decades, invalidating short recency cutoffs"
      originalBasis := "Across n = 4,817 private sessions, overall mean delay is 23.9 years, 57.4% did not disclose until adulthood, and >58% reported abuse in religious institutions"
      formalParameterTag := "safeguarding.aurc_min_sex_mean_delay_years=206/10"
      isContested := false }

  , { readingId := "R.EMPP.AURC.SELF_SELECTION_REPRESENTATIVENESS"
      sourceId := "SRC.EMPP.AURC.DISCLOSURE.2017"
      label := "Private-session shares reflect survivors who came forward to the Royal Commission rather than random population sampling"
      originalBasis := "Commission reports emphasize that religious-institution share (58.1%-58.6%) and mean delays come from voluntary private-session attendees and represent lower bounds on total undisclosed harm"
      formalParameterTag := "safeguarding.aurc_private_session_selection_caveat=true"
      isContested := true }

  , { readingId := "R.EMPP.BODIEN.MULTIMODAL_SENSITIVITY_GAIN"
      sourceId := "SRC.EMPP.BODIEN.SUBGROUPS.2024"
      label := "Dual fMRI+EEG assessment detects CMD at more than triple the pooled single-modality rate (36/79 vs 24/162)"
      originalBasis := "Across 241 behaviorally unresponsive patients, CMD appears in 28/140 (20%) coma/VS and 32/101 (31.7%) MCS-, rising from 14.8% under single-modality testing to 45.6% under dual fMRI+EEG"
      formalParameterTag := "clinical.bodien_dual_modality_cmd_rate=36/79"
      isContested := false }

  , { readingId := "R.EMPP.BODIEN.SITE_AND_CONVENIENCE_SELECTION"
      sourceId := "SRC.EMPP.BODIEN.SUBGROUPS.2024"
      label := "Higher dual-modality CMD detection partly reflects center-level protocols, chronicity, and convenience-sample selection"
      originalBasis := "Participants were not randomized between single and dual modalities across the 6 centers, and CMD-positive patients were younger, more often traumatic, and assessed later (10.7 vs 4.3 mo)"
      formalParameterTag := "clinical.bodien_modality_assignment_randomized=false"
      isContested := true } ]

theorem empiricalPublishedSources_valid :
    sourceIdsValid empiricalPublishedSources = true := by
  decide

theorem empiricalPublishedIntervals_valid :
    allIntervalsValid empiricalPublishedSources = true := by
  decide +kernel

theorem empiricalPublishedReadings_valid :
    readingsValid empiricalPublishedSources empiricalPublishedReadings = true := by
  decide

theorem empiricalPublishedSources_count :
    7 ≤ empiricalPublishedSources.length := by
  decide

theorem aurc_dated_records_and_bodien_table3_valid :
    sourceIdsValid [aurcMay2017SnapshotRecord, aurcFinalInquiryCompilationRecord] = true ∧
    allIntervalsValid [aurcMay2017SnapshotRecord, aurcFinalInquiryCompilationRecord] = true ∧
    aurcMay2017SnapshotRecord.id ≠ aurcFinalInquiryCompilationRecord.id ∧
    (3511 : Nat) + 2601 = 6112 ∧
    (6112 : Nat) + 763 = 6875 ∧
    (3511 : Nat) + 763 = 4274 ∧
    (43 : Nat) + 69 = 112 ∧
    (25 : Nat) + 18 = 43 ∧
    (36 / 79 : Rat) < 25 / 43 ∧
    (36 / 79 : Rat) / (25 / 43) = 1548 / 1975 ∧
    (24 / 162 : Rat) < 18 / 69 := by
  decide +kernel

end DDF.Sources
