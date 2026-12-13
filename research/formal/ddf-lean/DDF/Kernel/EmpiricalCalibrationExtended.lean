import Mathlib.Tactic
import DDF.Sources
import DDF.Kernel.EmpiricalCalibrationFoundations

/-!
# Extended Empirical Calibration Foundations (Published Tables)

Connects the citation-verified primary published empirical tables registered in
`DDF.Sources.EmpiricalPublishedTables` (`SRC.EMPP.*`), cross-referenced with
`DDF.Sources.Empirical` (`SRC.EMP.*`) and `DDF.Sources.EmpiricalExtended`
(`SRC.EMPX.*`), directly to kernel-checked cosmological, pedagogical,
multiscale-aging, safeguarding, and clinical covert-consciousness theorems.

Every numeric parameter below is read programmatically via
`lookupPublishedBound`, `pubLower`, `pubPoint`, and `pubUpper` (and via
`boundLower`, `boundPoint`, `boundUpper` for cross-registry comparisons):
0. `empiricalPublishedTables_all_bounds_wellformed` (well-formed intervals,
   non-empty bounds, and unique source, reading, and bound-label identifiers)
1. `hubble_tension_three_way_bracketing` (Planck 2018 vs SH0ES 2022 vs CCHP
   JWST JAGB/TRGB/Cepheids three-way bracketing and universal separation bound)
2. `roediger_karpicke_dual_horizon_inversion_verified` (Exp 1 & Exp 2 exact
   dual-horizon retrieval inversion and convex horizon-weight crossover thresholds)
3. `dunlosky_cepeda_pedagogy_utility_partition` (Dunlosky 2013 2/3/5 utility
   partition and Cepeda 2006 259/271 spacing advantage)
4. `who_icope_intrinsic_capacity_decline_floor` (Cao et al. 2024 WHO ICOPE
   pooled decline floor > 1/2 and population scaffolding deficit bound)
5. `aurc_disclosure_delay_gender_and_institution_bounds` (Australian Royal
   Commission 2017 multi-decade gender-stratified latency, religious share, and
   anti-recency lookback bound)
6. `bodien2024_subgroup_and_multimodal_detection_gain` (Bodien et al. 2024 NEJM
   coma/VS vs MCS- subgroup stratification and > 3x dual fMRI+EEG detection gain)
-/

namespace DDF.Kernel.EmpiricalCalibrationExtended

open DDF.Sources
open DDF.Kernel.EmpiricalCalibrationFoundations

/-- Look up a registered `RationalInterval` by `(sourceId, boundLabel)` in
`DDF.Sources.empiricalPublishedSources`. -/
def lookupPublishedBound (srcId boundLabel : String) : Option RationalInterval :=
  lookupBoundIn empiricalPublishedSources srcId boundLabel

/-- Return the lower endpoint when the published interval exists. -/
def pubLower? (srcId boundLabel : String) : Option Rat :=
  (lookupPublishedBound srcId boundLabel).map RationalInterval.lower

/-- Return the published point estimate when the interval supplies one. -/
def pubPoint? (srcId boundLabel : String) : Option Rat :=
  (lookupPublishedBound srcId boundLabel).bind RationalInterval.point

/-- Return the upper endpoint when the published interval exists. -/
def pubUpper? (srcId boundLabel : String) : Option Rat :=
  (lookupPublishedBound srcId boundLabel).map RationalInterval.upper

/-- Extract the lower endpoint of a published-table empirical bound, or `0` if absent. -/
def pubLower (srcId boundLabel : String) : Rat :=
  (pubLower? srcId boundLabel).getD 0

/-- Extract the point estimate of a published-table empirical bound, or `0` if absent. -/
def pubPoint (srcId boundLabel : String) : Rat :=
  (pubPoint? srcId boundLabel).getD 0

/-- Extract the upper endpoint of a published-table empirical bound, or `0` if absent. -/
def pubUpper (srcId boundLabel : String) : Rat :=
  (pubUpper? srcId boundLabel).getD 0

/-- Check that every empirical source record in a list has duplicate-free bound labels. -/
def allBoundLabelsNoDups (sources : List SourceRecord) : Bool :=
  sources.all fun s =>
    match s.payload with
    | .empirical a => listNoDups (a.quantitativeBounds.map Prod.fst)
    | _ => true

/-! ## 0. Published-Table Registry Well-Formedness and ID Uniqueness -/

private theorem interval_bounds_of_isValid {iv : RationalInterval} (h : iv.isValid = true) :
    iv.lower ≤ iv.upper ∧ (∀ p, iv.point = some p → iv.lower ≤ p ∧ p ≤ iv.upper) := by
  unfold RationalInterval.isValid at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_⟩
  intro p hp
  have h2 := h.2
  rw [hp] at h2
  dsimp only at h2
  exact of_decide_eq_true h2

/-- Every `RationalInterval` in `empiricalPublishedSources` satisfies
`lower ≤ upper` and `lower ≤ p ≤ upper` whenever `point = some p`, every record
carries quantitative bounds with duplicate-free bound labels, and all source and
reading identifiers are unique and valid (`listNoDups`). -/
theorem empiricalPublishedTables_all_bounds_wellformed :
    allIntervalsValid empiricalPublishedSources = true ∧
    empiricalPublishedSources.all SourceRecord.hasQuantitativeBounds = true ∧
    sourceIdsValid empiricalPublishedSources = true ∧
    listNoDups (empiricalPublishedSources.map SourceRecord.id) = true ∧
    readingsValid empiricalPublishedSources empiricalPublishedReadings = true ∧
    listNoDups (empiricalPublishedReadings.map ReadingOption.readingId) = true ∧
    allBoundLabelsNoDups empiricalPublishedSources = true ∧
    (∀ s ∈ empiricalPublishedSources, ∀ a, s.payload = .empirical a →
      ∀ kv ∈ a.quantitativeBounds,
        kv.2.lower ≤ kv.2.upper ∧
        (∀ p, kv.2.point = some p → kv.2.lower ≤ p ∧ p ≤ kv.2.upper)) := by
  have hBool :
      allIntervalsValid empiricalPublishedSources = true ∧
      empiricalPublishedSources.all SourceRecord.hasQuantitativeBounds = true ∧
      sourceIdsValid empiricalPublishedSources = true ∧
      listNoDups (empiricalPublishedSources.map SourceRecord.id) = true ∧
      readingsValid empiricalPublishedSources empiricalPublishedReadings = true ∧
      listNoDups (empiricalPublishedReadings.map ReadingOption.readingId) = true ∧
      allBoundLabelsNoDups empiricalPublishedSources = true := by
    decide +kernel
  rcases hBool with ⟨hInt, hHas, hSrc, hSrcNoDups, hRead, hReadNoDups, hLblNoDups⟩
  refine ⟨hInt, hHas, hSrc, hSrcNoDups, hRead, hReadNoDups, hLblNoDups, ?_⟩
  intro s hs a ha ⟨lbl, iv⟩ hkv
  have hAll : empiricalPublishedSources.all SourceRecord.intervalsValid = true := hInt
  have hsValid : s.intervalsValid = true := List.all_eq_true.mp hAll s hs
  unfold SourceRecord.intervalsValid at hsValid
  rw [ha] at hsValid
  dsimp only at hsValid
  have hiv : iv.isValid = true := List.all_eq_true.mp hsValid (lbl, iv) hkv
  exact interval_bounds_of_isValid hiv

/-- Published bounds used as point estimates, in source table order. -/
def empiricalPublishedPointQueries : List (String × String) :=
  [ ("SRC.EMPP.RIESS.SHOES.2022", "shoes_2022_planck_tension_sigma")
  , ("SRC.EMPP.FREEDMAN.CCHP.2024", "cchp_trgb_hst_jwst_h0_stat_km_s_mpc")
  , ("SRC.EMPP.FREEDMAN.CCHP.2024", "cchp_trgb_jwst_h0_stat_km_s_mpc")
  , ("SRC.EMPP.FREEDMAN.CCHP.2024", "cchp_jagb_jwst_h0_stat_km_s_mpc")
  , ("SRC.EMPP.FREEDMAN.CCHP.2024", "cchp_cepheids_jwst_h0_stat_km_s_mpc")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_ss_5min_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_st_5min_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_ss_2day_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_st_2day_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_ss_1week_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp1_st_1week_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_ssss_5min_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_ssst_5min_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_sttt_5min_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_ssss_1week_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_ssst_1week_recall")
  , ("SRC.EMPP.ROEDIGER.KARPICKE.2006", "exp2_sttt_1week_recall")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_articles_n")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_experiments_n")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_assessments_n")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_spaced_vs_massed_comparisons_n")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_spaced_outperformed_massed_n")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_massed_mean_recall")
  , ("SRC.EMPP.CEPEDA.SPACING.2006", "cepeda_spaced_mean_recall")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_total_techniques_n")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_high_utility_count")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_moderate_utility_count")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_low_utility_count")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_high_utility_share")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_moderate_utility_share")
  , ("SRC.EMPP.DUNLOSKY.2013", "dunlosky_low_utility_share")
  , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "who_icope_core_domains_n")
  , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "cao_2024_included_studies_n")
  , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "cao_2024_total_participants_n")
  , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "cao_2024_pooled_ic_decline_prevalence_95ci")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_mean_disclosure_delay_years")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_male_mean_disclosure_delay_years")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_female_mean_disclosure_delay_years")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_disclosure_delay_sample_n")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_private_sessions_total_n")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_private_sessions_may2017_survivors_n")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_religious_institution_survivors_n")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_religious_institution_share")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_disclosed_as_child_share")
  , ("SRC.EMPP.AURC.DISCLOSURE.2017", "aurc_disclosed_in_adulthood_share")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_total_cohort_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_unresponsive_cohort_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_responsive_cohort_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_coma_vs_subgroup_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_coma_vs_cmd_count")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_coma_vs_cmd_rate")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_mcs_minus_subgroup_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_mcs_minus_cmd_count")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_mcs_minus_cmd_rate")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_dual_modality_assessed_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_dual_modality_cmd_count")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_dual_modality_cmd_rate")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_single_modality_assessed_n")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_single_modality_fmri_only_cmd_count")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_single_modality_eeg_only_cmd_count")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_single_modality_cmd_rate")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_cmd_median_post_injury_months")
  , ("SRC.EMPP.BODIEN.SUBGROUPS.2024", "bodien_non_cmd_median_post_injury_months")
  ]

/-- All published bounds used below, including the three queried only for endpoints. -/
def empiricalPublishedBoundQueries : List (String × String) :=
  empiricalPublishedPointQueries ++
    [ ("SRC.EMPP.RIESS.SHOES.2022", "shoes_2022_baseline_h0_km_s_mpc")
    , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "cao_2024_china_ic_decline_prevalence_95ci")
    , ("SRC.EMPP.WHO.ICOPE.AGING.2024", "cao_2024_non_china_ic_decline_prevalence_95ci")
    ]

private theorem lookupPublishedBound_mem_allDeepSources {srcId lbl : String} {iv : RationalInterval}
    (h : lookupPublishedBound srcId lbl = some iv) :
    ∃ src ∈ allDeepSources, ∃ e,
      src.id = srcId ∧ src.payload = .empirical e ∧ (lbl, iv) ∈ e.quantitativeBounds :=
  lookupBoundIn_provenance
    (fun _ hs => by simp only [allDeepSources, List.mem_append, hs, true_or, or_true]) h

set_option maxRecDepth 32768 in
/-- Every registered query returns an ordered interval from its empirical source.
Every registered point query also has a published point estimate. -/
theorem empiricalPublished_all_queries_resolve :
    empiricalPublishedBoundQueries.length = 66 ∧
    empiricalPublishedPointQueries.length = 63 ∧
    (∀ q ∈ empiricalPublishedBoundQueries, ∃ iv,
      lookupPublishedBound q.1 q.2 = some iv ∧ iv.lower ≤ iv.upper ∧
      ∃ src ∈ allDeepSources, ∃ e,
        src.id = q.1 ∧ src.payload = .empirical e ∧ (q.2, iv) ∈ e.quantitativeBounds) ∧
    (∀ q ∈ empiricalPublishedPointQueries, ∃ iv,
      lookupPublishedBound q.1 q.2 = some iv ∧ iv.point.isSome = true) := by
  have hBounds : (empiricalPublishedBoundQueries.all fun q =>
      (lookupPublishedBound q.1 q.2).any fun iv => decide (iv.lower ≤ iv.upper)) = true := by
    decide +kernel
  have hPoints : (empiricalPublishedPointQueries.all fun q =>
      (lookupPublishedBound q.1 q.2).any fun iv => iv.point.isSome) = true := by
    decide +kernel
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro q hq
    obtain ⟨iv, hLookup, hOrder⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp hBounds q hq)
    exact ⟨iv, hLookup, of_decide_eq_true hOrder, lookupPublishedBound_mem_allDeepSources hLookup⟩
  · intro q hq
    exact (Option.any_eq_true _ _).mp (List.all_eq_true.mp hPoints q hq)

/-! ## 1. Three-Way Hubble Tension Bracketing (Planck 2018 vs SH0ES 2022 vs CCHP JWST) -/

private theorem planck_h0_upper_exact :
    boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" = (679 / 10 : Rat) := by
  decide +kernel

private theorem shoes_2022_h0_lower_exact :
    pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" = (7200 / 100 : Rat) := by
  decide +kernel

/-- Cross-referencing `SRC.EMP.PLANCK.2018`, `SRC.EMPX.DESI.BAO.2025`,
`SRC.EMPP.RIESS.SHOES.2022`, and `SRC.EMPP.FREEDMAN.CCHP.2024`:
(a) Planck 2018 1-sigma upper bound (`67.90`) lies strictly below SH0ES 2022
    1-sigma lower bound (`72.00`) by exact gap `41/10 = 4.10 > 4 km/s/Mpc`
    (published `5`-sigma tension);
(b) CCHP JWST JAGB point estimate (`67.80`) sits inside BOTH the Planck 2018
    1-sigma interval `[66.82, 67.90]` and the Planck-DESI early-universe bracket
    `[66.82, 68.45]`, while its stat 1-sigma upper bound (`69.97`), JWST TRGB
    stat upper (`70.60`), and combined HST+JWST TRGB stat upper (`71.61`) all
    remain strictly below the SH0ES 2022 lower bound (`72.00`);
(c) Conversely, the CCHP JWST Cepheid point estimate (`72.05`) sits inside the
    SH0ES 2022 1-sigma interval `[72.00, 74.08]`, pinpointing the empirical
    systematics-versus-new-physics hinge;
(d) Every single rational `H : Rat` violates at least one of the Planck 2018 or
    SH0ES 2022 1-sigma bounds by at least `41/20 = 2.05 km/s/Mpc`. -/
theorem hubble_tension_three_way_bracketing :
    let planckLo := boundLower "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc"
    let planckHi := boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc"
    let desiHi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc"
    let shoesLo := pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc"
    let shoesHi := pubUpper "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc"
    let shoesSigma := pubPoint "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_planck_tension_sigma"
    let jagbPt := pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc"
    let jagbHi := pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc"
    let trgbJwstPt := pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_jwst_h0_stat_km_s_mpc"
    let trgbJwstHi := pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_jwst_h0_stat_km_s_mpc"
    let trgbAllPt := pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_hst_jwst_h0_stat_km_s_mpc"
    let trgbAllHi := pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_hst_jwst_h0_stat_km_s_mpc"
    let cephPt := pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_cepheids_jwst_h0_stat_km_s_mpc"
    planckHi < shoesLo ∧
    shoesLo - planckHi = 41 / 10 ∧
    (4 : Rat) < shoesLo - planckHi ∧
    shoesSigma = 5 ∧
    planckLo ≤ jagbPt ∧
    jagbPt ≤ planckHi ∧
    jagbPt ≤ desiHi ∧
    jagbHi < shoesLo ∧
    jagbPt < trgbJwstPt ∧
    trgbJwstPt < trgbAllPt ∧
    trgbAllPt < cephPt ∧
    trgbJwstHi < shoesLo ∧
    trgbAllHi < shoesLo ∧
    shoesLo ≤ cephPt ∧
    cephPt ≤ shoesHi ∧
    (∀ H : Rat, (41 / 20 : Rat) ≤ H - planckHi ∨ (41 / 20 : Rat) ≤ shoesLo - H) := by
  have hNum :
      boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" <
        pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" ∧
      pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" -
        boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" = 41 / 10 ∧
      (4 : Rat) <
        pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" -
        boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" ∧
      pubPoint "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_planck_tension_sigma" = 5 ∧
      boundLower "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" ≤
        pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc" ≤
        boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc" ≤
        boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc" ∧
      pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc" <
        pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_jagb_jwst_h0_stat_km_s_mpc" <
        pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_jwst_h0_stat_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_jwst_h0_stat_km_s_mpc" <
        pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_hst_jwst_h0_stat_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_hst_jwst_h0_stat_km_s_mpc" <
        pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_cepheids_jwst_h0_stat_km_s_mpc" ∧
      pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_jwst_h0_stat_km_s_mpc" <
        pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" ∧
      pubUpper "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_trgb_hst_jwst_h0_stat_km_s_mpc" <
        pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" ∧
      pubLower "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" ≤
        pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_cepheids_jwst_h0_stat_km_s_mpc" ∧
      pubPoint "SRC.EMPP.FREEDMAN.CCHP.2024" "cchp_cepheids_jwst_h0_stat_km_s_mpc" ≤
        pubUpper "SRC.EMPP.RIESS.SHOES.2022" "shoes_2022_baseline_h0_km_s_mpc" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  intro H
  rw [planck_h0_upper_exact, shoes_2022_h0_lower_exact]
  by_cases h : (41 / 20 : Rat) ≤ H - (679 / 10 : Rat)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-! ## 2. Dual-Horizon Pedagogy Inversion (Roediger & Karpicke 2006) -/

private theorem rk_exp1_ss_5m_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_5min_recall" = (81 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp1_st_5m_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_5min_recall" = (75 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp1_ss_1w_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_1week_recall" = (42 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp1_st_1w_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_1week_recall" = (56 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp2_ssss_5m_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_5min_recall" = (83 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp2_sttt_5m_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_5min_recall" = (71 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp2_ssss_1w_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_1week_recall" = (40 / 100 : Rat) := by
  decide +kernel

private theorem rk_exp2_sttt_1w_exact :
    pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_1week_recall" = (61 / 100 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPP.ROEDIGER.KARPICKE.2006`:
(a) Experiment 1 (`N = 120`) exhibits strict dual-horizon inversion: at 5 min
    `SS (81%) > ST (75%)`, whereas at 2 days (`ST 68% > SS 54%`) and 1 week
    (`ST 56% > SS 42%`) retrieval beats restudy by `+14/100` while cutting
    forgetting loss by more than half (`2 * 19/100 < 39/100`);
(b) Experiment 2 (`N = 180`) exhibits complete three-way order reversal:
    at 5 min `SSSS (83%) > SSST (78%) > STTT (71%)`, whereas at 1 week
    `STTT (61%) > SSST (56%) > SSSS (40%)` (gain `+21/100`), compressing
    forgetting loss by more than fourfold (`4 * 10/100 < 43/100`);
(c) For every convex horizon weight `w : Rat`, retrieval strictly beats pure
    restudy whenever `w > 3/10` in Exp 1 and whenever `w > 4/11` in Exp 2. -/
theorem roediger_karpicke_dual_horizon_inversion_verified :
    let ss5m := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_5min_recall"
    let st5m := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_5min_recall"
    let ss2d := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_2day_recall"
    let st2d := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_2day_recall"
    let ss1w := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_1week_recall"
    let st1w := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_1week_recall"
    let ssss5m := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_5min_recall"
    let ssst5m := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_5min_recall"
    let sttt5m := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_5min_recall"
    let ssss1w := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_1week_recall"
    let ssst1w := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_1week_recall"
    let sttt1w := pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_1week_recall"
    st5m < ss5m ∧
    ss2d < st2d ∧
    ss1w < st1w ∧
    st1w - ss1w = 14 / 100 ∧
    2 * (st5m - st1w) < ss5m - ss1w ∧
    sttt5m < ssst5m ∧
    ssst5m < ssss5m ∧
    ssss1w < ssst1w ∧
    ssst1w < sttt1w ∧
    sttt1w - ssss1w = 21 / 100 ∧
    4 * (sttt5m - sttt1w) < ssss5m - ssss1w ∧
    (∀ w : Rat, (3 / 10 : Rat) < w →
      (1 - w) * ss5m + w * ss1w < (1 - w) * st5m + w * st1w) ∧
    (∀ w : Rat, (4 / 11 : Rat) < w →
      (1 - w) * ssss5m + w * ssss1w < (1 - w) * sttt5m + w * sttt1w) := by
  have hNum :
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_5min_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_5min_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_2day_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_2day_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_1week_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_1week_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_1week_recall" -
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_1week_recall" = 14 / 100 ∧
      2 * (pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_5min_recall" -
            pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_st_1week_recall") <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_5min_recall" -
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp1_ss_1week_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_5min_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_5min_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_5min_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_5min_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_1week_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_1week_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssst_1week_recall" <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_1week_recall" ∧
      pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_1week_recall" -
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_1week_recall" = 21 / 100 ∧
      4 * (pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_5min_recall" -
            pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_sttt_1week_recall") <
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_5min_recall" -
        pubPoint "SRC.EMPP.ROEDIGER.KARPICKE.2006" "exp2_ssss_1week_recall" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_⟩
  · intro w hw
    rw [rk_exp1_ss_5m_exact, rk_exp1_ss_1w_exact, rk_exp1_st_5m_exact, rk_exp1_st_1w_exact]
    linarith
  · intro w hw
    rw [rk_exp2_ssss_5m_exact, rk_exp2_ssss_1w_exact, rk_exp2_sttt_5m_exact, rk_exp2_sttt_1w_exact]
    linarith

/-! ## 3. Pedagogy Utility Partition and Distributed-Practice Meta-Analysis (Dunlosky 2013 & Cepeda 2006) -/

private theorem cepeda_spaced_mean_exact :
    pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_mean_recall" = (47 / 100 : Rat) := by
  decide +kernel

private theorem cepeda_massed_mean_exact :
    pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_massed_mean_recall" = (37 / 100 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPP.DUNLOSKY.2013` and `SRC.EMPP.CEPEDA.SPACING.2006`:
(a) Dunlosky et al. (2013) partition 10 widely used study techniques exhaustively
    into `2` high-utility (`1/5`: practice testing, distributed practice), `3`
    moderate-utility (`3/10`), and `5` low-utility (`1/2`: including rereading
    and highlighting), with `high < moderate < low`;
(b) Cepeda et al. (2006) synthesize `839` assessments across `317` experiments
    in `184` articles, where spaced study outperforms equal-time massed study
    in `259/271` (`> 95/100`) direct comparisons and lifts mean recall from
    `37%` to `47%` (`+1/10` absolute, `> 25%` relative gain);
(c) For every positive item pool `M > 0`, distributed practice recovers an exact
    `M / 10` additional recalled items over massed study at Cepeda's pooled means. -/
theorem dunlosky_cepeda_pedagogy_utility_partition :
    let dTotal := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_total_techniques_n"
    let dHigh := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_count"
    let dMod := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_count"
    let dLow := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_count"
    let dHighSh := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_share"
    let dModSh := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_share"
    let dLowSh := pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_share"
    let cArticles := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_articles_n"
    let cExps := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_experiments_n"
    let cAssess := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_assessments_n"
    let cWins := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_outperformed_massed_n"
    let cCmp := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_vs_massed_comparisons_n"
    let cMassed := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_massed_mean_recall"
    let cSpaced := pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_mean_recall"
    dHigh + dMod + dLow = dTotal ∧
    dHighSh + dModSh + dLowSh = 1 ∧
    dHighSh = 1 / 5 ∧
    dLowSh = 1 / 2 ∧
    dHigh < dMod ∧
    dMod < dLow ∧
    cArticles = 184 ∧
    cExps = 317 ∧
    cAssess = 839 ∧
    (95 / 100 : Rat) < cWins / cCmp ∧
    cSpaced - cMassed = 1 / 10 ∧
    (5 / 4 : Rat) * cMassed < cSpaced ∧
    (∀ M : Rat, 0 < M → cSpaced * M - cMassed * M = (1 / 10 : Rat) * M) := by
  have hNum :
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_count" +
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_count" +
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_count" =
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_total_techniques_n" ∧
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_share" +
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_share" +
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_share" = 1 ∧
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_share" = 1 / 5 ∧
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_share" = 1 / 2 ∧
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_high_utility_count" <
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_count" ∧
      pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_moderate_utility_count" <
        pubPoint "SRC.EMPP.DUNLOSKY.2013" "dunlosky_low_utility_count" ∧
      pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_articles_n" = 184 ∧
      pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_experiments_n" = 317 ∧
      pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_assessments_n" = 839 ∧
      (95 / 100 : Rat) <
        pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_outperformed_massed_n" /
        pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_vs_massed_comparisons_n" ∧
      pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_mean_recall" -
        pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_massed_mean_recall" = 1 / 10 ∧
      (5 / 4 : Rat) * pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_massed_mean_recall" <
        pubPoint "SRC.EMPP.CEPEDA.SPACING.2006" "cepeda_spaced_mean_recall" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  intro M _hM
  rw [cepeda_spaced_mean_exact, cepeda_massed_mean_exact]
  ring

/-! ## 4. WHO ICOPE Intrinsic Capacity Decline Floor (Cao et al. 2024) -/

private theorem who_icope_pooled_lo_exact :
    pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci" =
      (570 / 1000 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPP.WHO.ICOPE.AGING.2024` (Cao et al. 2024, 15 studies,
`N = 33,070` community-dwelling older adults across `5` WHO ICOPE domains):
(a) Even the lower 95% CI bound (`570/1000`) strictly exceeds `1/2`, the pooled
    point estimate (`678/1000`) strictly exceeds `2/3`, and BOTH regional
    subgroups (China lower CI `532/1000` and non-China lower CI `598/1000`)
    stay strictly above `1/2`, while `1 - upper = 215/1000 > 1/5` confirms
    heterogeneity rather than uniform collapse;
(b) Quantitatively linking to multiscale aging repair/scaffolding capacity: for
    EVERY community cohort `N > 0`, any repair/scaffolding allocation covering
    at most half the cohort (`cap ≤ (1/2) * N`) leaves an unmet decline load of
    at least `(7/100) * N` even at the conservative lower 95% CI bound, and any
    positive per-person environmental scaffolding requirement `eReq > 0` scales
    strictly above `(1/2) * eReq` across the population. -/
theorem who_icope_intrinsic_capacity_decline_floor :
    let domains := pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "who_icope_core_domains_n"
    let studies := pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_included_studies_n"
    let participants := pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_total_participants_n"
    let pooledLo := pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci"
    let pooledPt := pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci"
    let pooledHi := pubUpper "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci"
    let chinaLo := pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_china_ic_decline_prevalence_95ci"
    let nonChinaLo := pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_non_china_ic_decline_prevalence_95ci"
    domains = 5 ∧
    studies = 15 ∧
    participants = 33070 ∧
    (1 / 2 : Rat) < pooledLo ∧
    (2 / 3 : Rat) < pooledPt ∧
    (1 / 5 : Rat) < 1 - pooledHi ∧
    (1 / 2 : Rat) < chinaLo ∧
    (1 / 2 : Rat) < nonChinaLo ∧
    (∀ N cap : Rat, 0 < N → cap ≤ (1 / 2 : Rat) * N →
      (7 / 100 : Rat) * N ≤ pooledLo * N - cap) ∧
    (∀ eReq : Rat, 0 < eReq →
      (1 / 2 : Rat) * eReq < pooledLo * eReq) := by
  have hNum :
      pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "who_icope_core_domains_n" = 5 ∧
      pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_included_studies_n" = 15 ∧
      pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_total_participants_n" = 33070 ∧
      (1 / 2 : Rat) <
        pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci" ∧
      (2 / 3 : Rat) <
        pubPoint "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci" ∧
      (1 / 5 : Rat) <
        1 - pubUpper "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_pooled_ic_decline_prevalence_95ci" ∧
      (1 / 2 : Rat) <
        pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_china_ic_decline_prevalence_95ci" ∧
      (1 / 2 : Rat) <
        pubLower "SRC.EMPP.WHO.ICOPE.AGING.2024" "cao_2024_non_china_ic_decline_prevalence_95ci" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · intro N cap _hN hCap
    rw [who_icope_pooled_lo_exact]
    linarith
  · intro eReq hE
    rw [who_icope_pooled_lo_exact]
    linarith

/-! ## 5. Australian Royal Commission Disclosure Latency, Gender Gap, and Institutional Share -/

private theorem aurc_female_delay_exact :
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years" =
      (206 / 10 : Rat) := by
  decide +kernel

private theorem aurc_overall_delay_exact :
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years" =
      (239 / 10 : Rat) := by
  decide +kernel

private theorem aurc_male_delay_exact :
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_male_mean_disclosure_delay_years" =
      (256 / 10 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPP.AURC.DISCLOSURE.2017` and cross-checking
`SRC.EMP.DISCLOSURE.DELAY`:
(a) Both female (`20.6` yr) and male (`25.6` yr) mean disclosure latencies
    strictly exceed `20` years, bracketing the overall mean (`23.9` yr) with an
    exact `5`-year male-over-female delay gap;
(b) Childhood (`42.6%`) and adulthood (`57.4%`) disclosures partition to `1`
    with a strict majority (`> 1/2`) waiting until adulthood;
(c) Survivors reporting abuse in religious institutions (`4,029 / 6,875 = 58.6%`,
    final compilation lower bound `58.1%`) strictly exceed `1/2`, across `8,013`
    total private sessions (`4,817` latency-coded);
(d) For EVERY short institutional recency or lookback window `W ≤ 20` years,
    `W` falls strictly below even the female mean delay and trails the overall
    mean by at least `3.9` years and the male mean by at least `5.6` years. -/
theorem aurc_disclosure_delay_gender_and_institution_bounds :
    let femaleDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years"
    let overallDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years"
    let maleDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_male_mean_disclosure_delay_years"
    let delayN := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosure_delay_sample_n"
    let may2017N := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n"
    let totalSessions := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_total_n"
    let religN := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_survivors_n"
    let religShareLo := pubLower "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share"
    let religSharePt := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share"
    let childShare := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_as_child_share"
    let adultShare := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_in_adulthood_share"
    (20 : Rat) < femaleDelay ∧
    femaleDelay < overallDelay ∧
    overallDelay < maleDelay ∧
    maleDelay - femaleDelay = 5 ∧
    overallDelay = boundPoint "SRC.EMP.DISCLOSURE.DELAY" "mean_institutional_disclosure_delay_years" ∧
    childShare + adultShare = 1 ∧
    (1 / 2 : Rat) < adultShare ∧
    religSharePt = religN / may2017N ∧
    (1 / 2 : Rat) < religShareLo ∧
    religShareLo < religSharePt ∧
    delayN < may2017N ∧
    may2017N < totalSessions ∧
    (∀ W : Rat, W ≤ 20 →
      W < femaleDelay ∧
      (39 / 10 : Rat) ≤ overallDelay - W ∧
      (56 / 10 : Rat) ≤ maleDelay - W) := by
  have hNum :
      (20 : Rat) <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years" <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years" <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_male_mean_disclosure_delay_years" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_male_mean_disclosure_delay_years" -
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years" = 5 ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years" =
        boundPoint "SRC.EMP.DISCLOSURE.DELAY" "mean_institutional_disclosure_delay_years" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_as_child_share" +
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_in_adulthood_share" = 1 ∧
      (1 / 2 : Rat) <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_in_adulthood_share" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share" =
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_survivors_n" /
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n" ∧
      (1 / 2 : Rat) <
        pubLower "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share" ∧
      pubLower "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share" <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_religious_institution_share" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosure_delay_sample_n" <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n" ∧
      pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n" <
        pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_total_n" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  intro W hW
  rw [aurc_female_delay_exact, aurc_overall_delay_exact, aurc_male_delay_exact]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 6. Bodien et al. (2024) NEJM Subgroup Stratification and Multimodal Detection Gain -/

private theorem bodien_dual_rate_exact :
    pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_rate" =
      (36 / 79 : Rat) := by
  decide +kernel

private theorem bodien_single_rate_exact :
    pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_cmd_rate" =
      (24 / 162 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPP.BODIEN.SUBGROUPS.2024` and cross-checking
`SRC.EMPX.BODIEN.CMD.2024`:
(a) Exact cohort conservation across behavioral subgroups (`140` coma/VS + `101`
    MCS- = `241` unresponsive; `241 + 112 = 353` total; `28 + 32 = 60` CMD) and
    modalities (`79` dual fMRI+EEG + `162` single-modality = `241`; `36 + 11 + 13 = 60`);
(b) Even in coma/vegetative state with zero behavioral signs of awareness, CMD
    occurs in exactly `28/140 = 1/5` (`20%`), rising to `32/101 > 31/100` in MCS-;
(c) Dual fMRI+EEG detection (`36/79 > 45/100`) strictly exceeds triple the
    pooled single-modality detection rate (`24/162 < 15/100`; `3 * single < dual`)
    with an absolute gain exceeding `30` percentage points (`3/10 < dual - single`),
    paired with > 2x longer median post-injury time (`10.7` vs `4.3` months);
(d) For EVERY unresponsive cohort `K > 0`, dual fMRI+EEG recovers strictly more
    than `(3/10) * K` additional CMD cases relative to single-modality screening
    at Bodien 2024's observed rates. -/
theorem bodien2024_subgroup_and_multimodal_detection_gain :
    let nTotal := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_total_cohort_n"
    let nUnresp := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_unresponsive_cohort_n"
    let nResp := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_responsive_cohort_n"
    let comaN := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_subgroup_n"
    let comaCmd := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_count"
    let comaRate := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_rate"
    let mcsN := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_subgroup_n"
    let mcsCmd := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_count"
    let mcsRate := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_rate"
    let dualN := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_assessed_n"
    let dualCmd := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_count"
    let dualRate := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_rate"
    let singleN := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_assessed_n"
    let fmriOnlyCmd := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_fmri_only_cmd_count"
    let eegOnlyCmd := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_eeg_only_cmd_count"
    let singleRate := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_cmd_rate"
    let cmdMonths := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_cmd_median_post_injury_months"
    let nonCmdMonths := pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_non_cmd_median_post_injury_months"
    nUnresp + nResp = nTotal ∧
    comaN + mcsN = nUnresp ∧
    dualN + singleN = nUnresp ∧
    comaCmd + mcsCmd = dualCmd + fmriOnlyCmd + eegOnlyCmd ∧
    (comaCmd + mcsCmd) / nUnresp =
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" ∧
    comaRate = 1 / 5 ∧
    comaRate < mcsRate ∧
    (31 / 100 : Rat) < mcsRate ∧
    singleRate < 15 / 100 ∧
    (45 / 100 : Rat) < dualRate ∧
    3 * singleRate < dualRate ∧
    (3 / 10 : Rat) < dualRate - singleRate ∧
    2 * nonCmdMonths < cmdMonths ∧
    (∀ K : Rat, 0 < K → (3 / 10 : Rat) * K < (dualRate - singleRate) * K) := by
  have hNum :
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_unresponsive_cohort_n" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_responsive_cohort_n" =
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_total_cohort_n" ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_subgroup_n" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_subgroup_n" =
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_unresponsive_cohort_n" ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_assessed_n" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_assessed_n" =
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_unresponsive_cohort_n" ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_count" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_count" =
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_count" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_fmri_only_cmd_count" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_eeg_only_cmd_count" ∧
      (pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_count" +
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_count") /
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_unresponsive_cohort_n" =
        boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_rate" = 1 / 5 ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_coma_vs_cmd_rate" <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_rate" ∧
      (31 / 100 : Rat) <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_mcs_minus_cmd_rate" ∧
      pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_cmd_rate" < 15 / 100 ∧
      (45 / 100 : Rat) <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_rate" ∧
      3 * pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_cmd_rate" <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_rate" ∧
      (3 / 10 : Rat) <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_dual_modality_cmd_rate" -
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_single_modality_cmd_rate" ∧
      2 * pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_non_cmd_median_post_injury_months" <
        pubPoint "SRC.EMPP.BODIEN.SUBGROUPS.2024" "bodien_cmd_median_post_injury_months" := by
    decide +kernel
  rcases hNum with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_⟩
  intro K hK
  rw [bodien_dual_rate_exact, bodien_single_rate_exact]
  linarith

end DDF.Kernel.EmpiricalCalibrationExtended
