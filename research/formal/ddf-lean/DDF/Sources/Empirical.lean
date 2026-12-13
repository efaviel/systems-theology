import DDF.Sources.Schema
import DDF.Sources.EmpiricalAgency

/-!
# Empirical, Scientific, Clinical, and Policy Primary Sources

Standalone, book-independent registry of primary empirical and scientific anchors
entering the DDF formal kernel across four domains:
1. Cosmology and fundamental physics (CMB age and Hubble parameters, geodesic
   incompleteness, Landauer erasure bounds and experimental verification,
   thermodynamic uncertainty relations, loophole-free Bell tests, and Bekenstein
   entropy bounds).
2. Paleobiology, evolutionary origins, and pre-human animal pain (metazoan
   molecular clocks, Cambrian radiation geochronology, Phanerozoic mass
   extinctions, vertebrate and invertebrate nociception criteria, early
   predatory boring and durophagy paleopathology, and early Homo sapiens
   chronology).
3. Information theory, mind, AI alignment, and cognitive science (Shannon
   communication theory, Kolmogorov complexity, Goodhart proxy collapse,
   differential privacy, bereavement-experience phenomenology, attachment
   meta-analysis, learned-optimization and reward-gaming bounds, and
   reproducibility baselines).
4. Public policy, clinical care, safeguarding, and institutional accountability
   (SNAP take-up and targeting RCT, Camden Coalition care-transition RCT,
   statutory safeguarding inquiry findings, corporate fraud whistleblowing,
   delayed abuse disclosure latency, restorative justice RCTs and coercion
   contraindications, multidimensional capability floors, inter-rater judgment
   noise, social conformity, reconstructive eyewitness memory, moral injury and
   institutional betrayal, and adverse childhood experience dose-response).

Raw empirical bounds are separated from contested formal interpretations via
multi-sided `ReadingOption` records (`empiricalReadings`).
-/

namespace DDF.Sources

/-- Primary scientific, empirical, clinical, and policy source anchors with
exact citations, identifiers, study designs, scopes, and kernel-checked
`RationalInterval` bounds. -/
def empiricalSources : List SourceRecord :=
  [ -- ========================================================================
    -- 1. Cosmology and Fundamental Physics
    -- ========================================================================
    { id := "SRC.EMP.PLANCK.2018"
      title := "Planck 2018 Cosmological Parameters (CMB Age and Expansion)"
      payload := .empirical
        { citation := "Planck Collaboration (Aghanim, N., et al.) (2020), Planck 2018 results. VI. Cosmological parameters, Astronomy & Astrophysics 641, A6"
          identifier := "DOI:10.1051/0004-6361/201833910"
          studyDesign := "Full-mission satellite CMB temperature, polarization, and lensing likelihood analysis under flat Lambda-CDM"
          sampleOrScope := "Age and Hubble constant estimates from Planck TT,TE,EE+lowE+lensing and from the same data combined with BAO. Both columns report 68% credible intervals."
          quantitativeBounds :=
            [ ("cosmic_age_gyr",
                { lower := 13774 / 1000
                  point := some (13797 / 1000)
                  upper := 13820 / 1000
                  unit := "Gyr (13.797 +/- 0.023 Gyr, 68% credible interval, TT,TE,EE+lowE+lensing)" })
            , ("hubble_constant_km_s_mpc",
                { lower := Rat.mk' 3341 50
                  point := some (Rat.mk' 1684 25)
                  upper := Rat.mk' 679 10
                  unit := "km/s/Mpc (67.36 +/- 0.54)" })
            , ("cosmic_age_with_bao_gyr",
                { lower := 13767 / 1000
                  point := some (13787 / 1000)
                  upper := 13807 / 1000
                  unit := "Gyr (13.787 +/- 0.020 Gyr, 68% credible interval, TT,TE,EE+lowE+lensing+BAO)" })
            , ("hubble_constant_with_bao_km_s_mpc",
                { lower := 6724 / 100
                  point := some (6766 / 100)
                  upper := 6808 / 100
                  unit := "km/s/Mpc (67.66 +/- 0.42, 68% credible interval, TT,TE,EE+lowE+lensing+BAO)" }) ] } }

  , { id := "SRC.EMP.BGV.2003"
      title := "Borde-Guth-Vilenkin Past Geodesic Incompleteness Theorem"
      payload := .empirical
        { citation := "Borde, A., Guth, A. H., & Vilenkin, A. (2003), Inflationary Spacetimes Are Incomplete in Past Directions, Physical Review Letters 90(15), 151301"
          identifier := "DOI:10.1103/PhysRevLett.90.151301"
          studyDesign := "Kinematic Lorentzian-geometry theorem independent of Einstein equations and energy conditions"
          sampleOrScope := "Any classical spacetime region with strictly positive average expansion rate H_avg > 0 along past-directed non-spacelike geodesics"
          quantitativeBounds :=
            [ ("null_geodesic_affine_product_upper_bound",
                { lower := 0
                  point := some 1
                  upper := 1
                  unit := "dimensionless (H_avg * Delta_lambda <= 1)" }) ] } }

  , { id := "SRC.EMP.LANDAUER.1961"
      title := "Landauer Thermodynamic Lower Bound on Logical Bit Erasure"
      payload := .empirical
        { citation := "Landauer, R. (1961), Irreversibility and Heat Generation in the Computing Process, IBM Journal of Research and Development 5(3), 183-191"
          identifier := "DOI:10.1147/rd.53.0183"
          studyDesign := "Statistical-mechanical derivation linking logical irreversibility to phase-space compression and heat dissipation"
          sampleOrScope := "Resetting one classical bit in thermal contact with a bath at temperature T dissipates at least k_B * T * ln(2)"
          quantitativeBounds :=
            [ ("min_erasure_dissipation_per_bit_kbt",
                { lower := Rat.mk' 693147 1000000
                  point := none
                  upper := Rat.mk' 173287 250000
                  unit := "k_B*T/bit (rational enclosure [0.693147, 0.693148] of ln 2)" }) ] } }

  , { id := "SRC.EMP.BERUT.2012"
      title := "Experimental Verification of Landauer Principle in Optical Double Well"
      payload := .empirical
        { citation := "Berut, A., Arakelyan, A., Petrosyan, A., Ciliberto, S., Dillenschneider, R., & Lutz, E. (2012), Experimental verification of Landauer's principle linking information and thermodynamics, Nature 483, 187-189"
          identifier := "DOI:10.1038/nature10872"
          studyDesign := "Single colloidal silica bead in modulated optical-tweezer double-well potential measuring mean dissipated heat across cycle durations"
          sampleOrScope := "Quasi-static one-bit erasure trajectories saturating the k_B * T * ln(2) thermodynamic floor at long cycle times"
          quantitativeBounds :=
            [ ("landauer_limit_kbt_enclosure",
                { lower := Rat.mk' 693147 1000000
                  point := none
                  upper := Rat.mk' 173287 250000
                  unit := "k_B*T/bit ([0.693147, 0.693148])" })
            , ("erasure_protocol_success_rate",
                { lower := Rat.mk' 9 10
                  point := some (Rat.mk' 19 20)
                  upper := 1
                  unit := "probability" }) ] } }

  , { id := "SRC.EMP.TUR.2015"
      title := "Thermodynamic and Quantum Uncertainty Relations"
      payload := .empirical
        { citation := "Barato, A. C., & Seifert, U. (2015), Thermodynamic Uncertainty Relation for Biomolecular Processes, Physical Review Letters 114(15), 158101; quantum extension: Hasegawa, Y. (2020), Phys. Rev. Lett. 125(5), 050601"
          identifier := "DOI:10.1103/PhysRevLett.114.158101; DOI:10.1103/PhysRevLett.125.050601"
          studyDesign := "Stochastic thermodynamics large-deviation bound and open quantum Markovian generalization"
          sampleOrScope := "Steady-state time-homogeneous Markov jump networks and continuous quantum measurement currents trading precision against entropy production"
          quantitativeBounds :=
            [ ("classical_tur_precision_dissipation_floor",
                { lower := 2
                  point := some 2
                  upper := 2
                  unit := "k_B (sigma * Var(J) / E[J]^2 >= 2 k_B)" }) ] } }

  , { id := "SRC.EMP.BELL.2015"
      title := "Loophole-Free Bell/CHSH Inequality Violation Across 1.3 km"
      payload := .empirical
        { citation := "Hensen, B., Bernien, H., Dreau, A. E., Reiserer, A., Kalb, N., Blok, M. S., Ruitenberg, J., Vermeulen, R. F. L., Schouten, R. N., Abellan, C., Amaya, W., Pruneri, V., Mitchell, M. W., Markham, M., Twitchen, D. J., Elkouss, D., Wehner, S., Taminiau, T. H., & Hanson, R. (2015), Loophole-free Bell inequality violation using electron spins separated by 1.3 kilometres, Nature 526, 682-686"
          identifier := "DOI:10.1038/nature15759"
          studyDesign := "Event-ready heralded entanglement of nitrogen-vacancy electron spins in diamond closing locality and detection loopholes simultaneously"
          sampleOrScope := "245 loophole-free Bell trials separated by 1.28 km yielding CHSH S = 2.42 +/- 0.20 against local-realist ceiling 2 (p = 0.039)"
          quantitativeBounds :=
            [ ("chsh_parameter_S",
                { lower := Rat.mk' 111 50
                  point := some (Rat.mk' 121 50)
                  upper := Rat.mk' 131 50
                  unit := "CHSH S (2.42 +/- 0.20; local-realist ceiling = 2)" })
            , ("spatial_separation_km",
                { lower := Rat.mk' 32 25
                  point := some (Rat.mk' 32 25)
                  upper := Rat.mk' 13 10
                  unit := "km (1.28 km line-of-sight)" })
            , ("loophole_free_trials_n",
                { lower := 245
                  point := some 245
                  upper := 245
                  unit := "trials" }) ] } }

  , { id := "SRC.EMP.BEKENSTEIN.1981"
      title := "Bekenstein Universal Upper Bound on Entropy-to-Energy Ratio"
      payload := .empirical
        { citation := "Bekenstein, J. D. (1981), Universal upper bound on the entropy-to-energy ratio for bounded systems, Physical Review D 23(2), 287-298"
          identifier := "DOI:10.1103/PhysRevD.23.287"
          studyDesign := "Generalized second law of thermodynamics and black-hole gedanken analysis for spatially bounded weakly gravitating systems"
          sampleOrScope := "Any physical system of total mass-energy E enclosed in radius R obeys S <= 2 * pi * k_B * E * R / (hbar * c)"
          quantitativeBounds :=
            [ ("bekenstein_dimensionless_coefficient_2pi",
                { lower := Rat.mk' 1256637 200000
                  point := none
                  upper := Rat.mk' 3141593 500000
                  unit := "k_B*E*R/(hbar*c) (rational enclosure [6.283185, 6.283186] of 2*pi)" }) ] } }

    -- ========================================================================
    -- 2. Paleobiology, Evolutionary Origins, and Pre-Human Animal Pain
    -- ========================================================================
  , { id := "SRC.EMP.BENTON.2022"
      title := "Fossil-Calibrated Molecular Clock for Crown-Animal Origins"
      payload := .empirical
        { citation := "Benton, M. J., Donoghue, P. C. J., Asher, R. J., Friedman, M., Near, T. J., & Vinther, J. (2015), Constraints on the timescale of animal evolutionary history, Palaeontologia Electronica 18.1.1FC; phylogenomic calibration syntheses: dos Reis et al. (2015), Current Biology 25(22), 2939-2950, and Howard, Giacomelli, Lozano-Fernandez, Edgecombe, Fleming, Kristensen, Ma, Olesen, Sorensen, Thomsen, Wills, Donoghue, & Pisani (2022), J. Geol. Soc. 179(3), jgs2021-107"
          identifier := "DOI:10.26879/424; DOI:10.1016/j.cub.2015.09.066; DOI:10.1144/jgs2021-107"
          studyDesign := "Fossil-calibrated Bayesian relaxed molecular clock synthesis constraining deep metazoan divergence"
          sampleOrScope := "Neoproterozoic crown-animal divergence summary interval [713, 757] Myr with asymmetric point estimate 733 Myr (distinct from the arithmetic midpoint 735 Myr of [713, 757])"
          quantitativeBounds :=
            [ ("crown_metazoa_divergence_myr",
                { lower := 713
                  point := some 733
                  upper := 757
                  unit := "Myr (asymmetric point estimate inside [713, 757], not midpoint 735)" }) ] } }

  , { id := "SRC.EMP.CAMBRIAN.2018"
      title := "High-Resolution U-Pb Geochronology of the Cambrian Radiation"
      payload := .empirical
        { citation := "Linnemann, U., Ovtcharova, M., Schaltegger, U., Gartner, A., Hautmann, M., Geyer, G., Vickers-Rich, P., Rich, T., Plessen, B., Hofmann, M., Zieger, J., Krause, R., Kriesfeld, L., & Smith, J. (2019; online 2018), New high-resolution age data from the Ediacaran-Cambrian boundary indicate rapid, ecologically driven onset of the Cambrian explosion, Terra Nova 31(1), 49-58"
          identifier := "DOI:10.1111/ter.12368"
          studyDesign := "High-precision U-Pb CA-ID-TIMS zircon geochronology across composite Ediacaran-Cambrian boundary sections in Namibia"
          sampleOrScope := "Stratigraphic onset of Phanerozoic bilaterian burrowing and rapid Cambrian metazoan radiation centered on 539 Myr within [535, 543] Myr (refined boundary 538.6-538.8 Ma)"
          quantitativeBounds :=
            [ ("cambrian_radiation_onset_myr",
                { lower := 535
                  point := some 539
                  upper := 543
                  unit := "Myr" })
            , ("ediacaran_cambrian_boundary_ma",
                { lower := Rat.mk' 2693 5
                  point := some (Rat.mk' 2694 5)
                  upper := 539
                  unit := "Ma (538.6 to 539.0 Ma)" })
            , ("ediacaran_lad_ash_bed_ma",
                { lower := 26939 / 50
                  point := some (53899 / 100)
                  upper := 2696 / 5
                  unit := "Ma (538.99 +/- 0.21 Ma U-Pb CA-ID-TIMS, Linnemann et al.)" })
            , ("cambrian_fad_ash_bed_ma",
                { lower := 53839 / 100
                  point := some (26929 / 50)
                  upper := 53877 / 100
                  unit := "Ma (538.58 +/- 0.19 Ma U-Pb CA-ID-TIMS, Linnemann et al.)" })
            , ("faunal_turnover_window_ka",
                { lower := 0
                  point := some 410
                  upper := 410
                  unit := "ka (410 ka midpoint transition window)" }) ] } }

  , { id := "SRC.EMP.EXTINCTIONS.SEPKOSKI"
      title := "Phanerozoic Marine Fossil Record and Big Five Mass Extinctions"
      payload := .empirical
        { citation := "Raup, D. M., & Sepkoski, J. J. Jr. (1982), Mass Extinctions in the Marine Fossil Record, Science 215(4539), 1501-1503"
          identifier := "DOI:10.1126/science.215.4539.1501"
          studyDesign := "Statistical time-series analysis of Phanerozoic marine family extinction rates across stratigraphic stages"
          sampleOrScope := "Across approximately 3,300 fossil marine families, Raup and Sepkoski (1982) found 4 of the 5 historically recognized Big Five events statistically above the declining background extinction rate. The Late Devonian extinction spanned two stages and missed their single-stage regression test. Historical estimates of end-Permian marine family loss range from 50% to 57%."
          quantitativeBounds :=
            [ ("big_five_mass_extinctions_count",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "events (Ordovician, Devonian, Permian, Triassic, Cretaceous)" })
            , ("end_permian_marine_family_loss_pct",
                { lower := 50
                  point := some 52
                  upper := 57
                  unit := "percent of marine families" })
            , ("statistically_distinct_events_1982",
                { lower := 4
                  point := some 4
                  upper := 4
                  unit := "events statistically above background regression in Raup and Sepkoski 1982; Late Devonian missed single-stage test" }) ] } }

  , { id := "SRC.EMP.NOCICEPTION.SNEDDON"
      title := "Comparative Neurobiological and Behavioral Criteria for Animal Pain"
      payload := .empirical
        { citation := "Sneddon, L. U., Elwood, R. W., Adamo, S. A., & Leach, M. C. (2014), Defining and assessing animal pain, Animal Behaviour 97, 201-212"
          identifier := "DOI:10.1016/j.anbehav.2014.09.007"
          studyDesign := "Comparative physiological, neuroanatomical, pharmacological, and motivational-tradeoff synthesis across animal taxa"
          sampleOrScope := "17 operational criteria distinguishing reflex nociception from affective pain across vertebrates, cephalopods, and decapod crustaceans"
          quantitativeBounds :=
            [ ("diagnostic_pain_criteria_count",
                { lower := 17
                  point := some 17
                  upper := 17
                  unit := "criteria" }) ] } }

  , { id := "SRC.EMP.PALEOPATHOLOGY.PREDATION"
      title := "Pre-Human Predatory Borings, Durophagy, and Paleopathology Record"
      payload := .empirical
        { citation := "Bengtson, S., & Zhao, Y. (1992), Predatorial Borings in Late Precambrian Mineralized Exoskeletons, Science 257(5068), 367-369; synthesis: Bicknell, R. D. C., & Paterson, J. R. (2018), Reappraising the early evidence of durophagy and drilling predation in the fossil record, Biological Reviews 93(2), 754-784"
          identifier := "DOI:10.1126/science.257.5068.367; DOI:10.1111/brv.12365"
          studyDesign := "Paleontological morphometric and taphonomic analysis of drilled shells, healed predation scars, and skeletal trauma across deep time"
          sampleOrScope := "Terminal Ediacaran Cloudina borings (~550 Myr) through Cambrian Stage 3-4 shell-crushing predation and Phanerozoic vertebrate bone pathology"
          quantitativeBounds :=
            [ ("earliest_predatory_boring_horizon_myr",
                { lower := 539
                  point := some 550
                  upper := 555
                  unit := "Myr" })
            , ("cambrian_durophagy_horizon_myr",
                { lower := 508
                  point := some 518
                  upper := 525
                  unit := "Myr" }) ] } }

  , { id := "SRC.EMP.HOMO.SAPIENS.HUBLIN"
      title := "Jebel Irhoud Fossils and Early Anatomically Modern Homo sapiens Horizon"
      payload := .empirical
        { citation := "Hublin, J.-J., Ben-Ncer, A., Bailey, S. E., Freidline, S. E., Neubauer, S., Skinner, M. M., Bergmann, I., Le Cabec, A., Benazzi, S., Harvati, K., & Gunz, P. (2017), New fossils from Jebel Irhoud, Morocco and the pan-African origin of Homo sapiens, Nature 546, 289-292; dating: Richter, D., et al. (2017), Nature 546, 293-296"
          identifier := "DOI:10.1038/nature22336; DOI:10.1038/nature22335"
          studyDesign := "Comparative geometric morphometrics of cranial and dental fossils paired with thermoluminescence dating of heated flint artifacts"
          sampleOrScope := "Jebel Irhoud hominin assemblage establishing pan-African early Homo sapiens presence around 315 kyr within [280, 350] kyr"
          quantitativeBounds :=
            [ ("jebel_irhoud_homo_sapiens_age_kyr",
                { lower := 280
                  point := some 315
                  upper := 350
                  unit := "kyr" })
            , ("jebel_irhoud_tl_weighted_mean_ka",
                { lower := 281
                  point := some 315
                  upper := 349
                  unit := "ka (315 +/- 34 ka TL weighted mean across 6 Layer 7 flints)" })
            , ("jebel_irhoud3_us_esr_tooth_ka",
                { lower := 254
                  point := some 286
                  upper := 318
                  unit := "ka (286 +/- 32 ka recalculated US-ESR hominin tooth)" }) ] } }

    -- ========================================================================
    -- 3. Information Theory, Mind, AI Alignment, and Cognitive Science
    -- ========================================================================
  , { id := "SRC.EMP.SHANNON.1948"
      title := "Shannon Mathematical Theory of Communication and Channel Capacity"
      payload := .empirical
        { citation := "Shannon, C. E. (1948), A Mathematical Theory of Communication, Bell System Technical Journal 27(3), 379-423 and 27(4), 623-656"
          identifier := "DOI:10.1002/j.1538-7305.1948.tb01338.x; DOI:10.1002/j.1538-7305.1948.tb00917.x"
          studyDesign := "Axiomatic and probabilistic coding theorems establishing source entropy, mutual information, and noisy-channel capacity"
          sampleOrScope := "Discrete memoryless and ergodic sources and noisy channels; binary source entropy bounded in [0, 1] bits per symbol"
          quantitativeBounds :=
            [ ("binary_source_entropy_bounds_bits",
                { lower := 0
                  point := some 1
                  upper := 1
                  unit := "bits/symbol (maximum attained at p = 1/2)" }) ] } }

  , { id := "SRC.EMP.KOLMOGOROV.1965"
      title := "Kolmogorov Algorithmic Information and Incompressibility Bounds"
      payload := .empirical
        { citation := "Kolmogorov, A. N. (1965), Three approaches to the quantitative definition of information, Problemy Peredachi Informatsii 1(1), 3-11; English trans. International Journal of Computer Mathematics 2(1-4), 157-168 (1968)"
          identifier := "DOI:10.1080/00207166808803030"
          studyDesign := "Computability-theoretic definition of descriptive complexity up to an additive machine constant and pigeonhole counting bounds"
          sampleOrScope := "Finite binary strings under universal prefix/plain Turing machines; at least half of all length-n strings have complexity K(x) >= n - 1"
          quantitativeBounds :=
            [ ("incompressible_string_fraction_bound",
                { lower := Rat.mk' 1 2
                  point := none
                  upper := 1
                  unit := "fraction of length-n bitstrings with K(x) >= n - 1" }) ] } }

  , { id := "SRC.EMP.GOODHART.1975"
      title := "Goodhart Law and Proxy Metric Collapse Under Optimization Pressure"
      payload := .empirical
        { citation := "Goodhart, C. A. E. (1975), Problems of Monetary Management: The U.K. Experience, in Papers in Monetary Economics Vol. I (Reserve Bank of Australia); reprinted in Monetary Theory and Practice (1984); audit corollary: Strathern, M. (1997), European Review 5(3), 305-321"
          identifier := "DOI:10.1007/978-1-349-17295-5_4; DOI:10.1002/(SICI)1234-981X(199707)5:3<305::AID-EURO184>3.0.CO;2-4"
          studyDesign := "Empirical monetary-control analysis and institutional audit ethnography documenting breakdown of statistical proxies once targeted for control"
          sampleOrScope := "Macroeconomic monetary aggregates and institutional performance indicators where proxy-target correlation can weaken or invert under pressure"
          quantitativeBounds :=
            [ ("proxy_target_correlation_range",
                { lower := Rat.mk' (-1) 1
                  point := none
                  upper := 1
                  unit := "correlation (positive baseline can invert under control pressure)" }) ] } }

  , { id := "SRC.EMP.DWORK.2006"
      title := "Differential Privacy Epsilon-Delta Indistinguishability Guarantees"
      payload := .empirical
        { citation := "Dwork, C., McSherry, F., Nissim, K., & Smith, A. (2006), Calibrating Noise to Sensitivity in Private Data Analysis, Theory of Cryptography Conference (TCC 2006), LNCS 3876, 265-284"
          identifier := "DOI:10.1007/11681878_14"
          studyDesign := "Formal cryptographic privacy framework calibrating randomized mechanism noise to worst-case L1 query sensitivity"
          sampleOrScope := "Adjacent statistical databases differing in one individual record; pure differential privacy sets failure probability delta = 0"
          quantitativeBounds :=
            [ ("dp_failure_probability_delta_range",
                { lower := 0
                  point := some 0
                  upper := 1
                  unit := "probability (pure epsilon-DP has delta = 0)" }) ] } }

  , { id := "SRC.EMP.ELSAESSER.2021"
      title := "Elsaesser et al. Bereavement-Experience Phenomenology Cohort"
      payload := .empirical
        { citation := "Elsaesser, E., Roe, C. A., Cooper, C. E., & Lorimer, D. (2021), The phenomenology and impact of hallucinations concerning the deceased, BJPsych Open 7(5), e148"
          identifier := "DOI:10.1192/bjo.2021.960"
          studyDesign := "Cross-national mixed-methods purposive online survey of bereaved adults reporting after-death sensory or presence impressions"
          sampleOrScope := "1,004 bereaved respondents across English, French, and Spanish language cohorts documenting sensory modalities, sense of presence, and grief comfort"
          quantitativeBounds :=
            [ ("bereaved_survey_cohort_n",
                { lower := 1004
                  point := some 1004
                  upper := 1004
                  unit := "respondents" })
            , ("survey_language_cohorts",
                { lower := 3
                  point := some 3
                  upper := 3
                  unit := "language groups (English, French, Spanish)" }) ] } }

  , { id := "SRC.EMP.ATTACHMENT.BOWLBY"
      title := "Developmental Attachment Security and Child Social Competence"
      payload := .empirical
        { citation := "Bowlby, J. (1969), Attachment and Loss, Vol. 1: Attachment (Basic Books); meta-analytic validation: Groh, A. M., Fearon, R. P., Bakermans-Kranenburg, M. J., van IJzendoorn, M. H., Steele, R. D., & Roisman, G. I. (2014), The significance of attachment security for children's social competence with peers: a meta-analytic study, Attachment & Human Development 16(2), 103-136"
          identifier := "DOI:10.1080/14616734.2014.883636"
          studyDesign := "Developmental attachment theory and random-effects meta-analysis across 80 independent observational samples"
          sampleOrScope := "N = 4,441 children assessed via observational attachment paradigms and subsequent peer social competence outcomes"
          quantitativeBounds :=
            [ ("meta_analysis_children_n",
                { lower := 4441
                  point := some 4441
                  upper := 4441
                  unit := "children across 80 samples" })
            , ("attachment_security_peer_competence_cohen_d",
                { lower := Rat.mk' 8 25
                  point := some (Rat.mk' 39 100)
                  upper := Rat.mk' 47 100
                  unit := "Cohen's d (0.39, 95% CI [0.32, 0.47])" })
            , ("disorganized_attachment_deficit_cohen_d",
                { lower := Rat.mk' 1 10
                  point := some (Rat.mk' 1 4)
                  upper := Rat.mk' 2 5
                  unit := "Cohen's d (0.25, 95% CI [0.10, 0.40])" }) ] } }

  , { id := "SRC.EMP.SCALING.ALIGNMENT"
      title := "Learned Optimization, Specification Gaming, and Reward Hacking Bounds"
      payload := .empirical
        { citation := "Hubinger, E., van Merwijk, C., Mikulik, V., Skalse, J., & Garrabrant, S. (2019), Risks from Learned Optimization in Advanced Machine Learning Systems, arXiv:1906.01820; formal characterization: Skalse, J., Howe, N., Krasheninnikov, D., & Krueger, D. (2022), Defining and Characterizing Reward Gaming, Advances in Neural Information Processing Systems (NeurIPS 2022)"
          identifier := "DOI:10.48550/arXiv.1906.01820; DOI:10.48550/arXiv.2209.13085"
          studyDesign := "Formal decision-theoretic analysis of mesa-optimization, deceptive alignment, and unhackable proxy reward pairs in Markov decision processes"
          sampleOrScope := "Stochastic policies over finite MDPs showing that non-trivial proxy rewards distinct from the true reward generally permit reward gaming"
          quantitativeBounds :=
            [ ("normalized_proxy_true_divergence_range",
                { lower := 0
                  point := none
                  upper := 1
                  unit := "normalized regret between proxy optimum and true objective" }) ] } }

  , { id := "SRC.EMP.OSC.REPRODUCIBILITY.2015"
      title := "Open Science Collaboration Reproducibility Project in Psychology"
      payload := .empirical
        { citation := "Open Science Collaboration (2015), Estimating the reproducibility of psychological science, Science 349(6251), aac4716"
          identifier := "DOI:10.1126/science.aac4716"
          studyDesign := "Pre-registered multi-lab direct replication project across 100 experimental and correlational studies from three leading psychology journals"
          sampleOrScope := "100 published findings: 97% of original studies reported p < 0.05 versus 36% of replications achieving p < 0.05"
          quantitativeBounds :=
            [ ("original_studies_significant_pct",
                { lower := 97
                  point := some 97
                  upper := 97
                  unit := "percent (p < 0.05)" })
            , ("replication_studies_significant_pct",
                { lower := 36
                  point := some 36
                  upper := 36
                  unit := "percent (p < 0.05)" }) ] } }

    -- ========================================================================
    -- 4. Public Policy, Clinical Care, and Safeguarding RCTs
    -- ========================================================================
  , { id := "SRC.EMP.SNAP.FINKELSTEIN.2019"
      title := "Finkelstein and Notowidigdo SNAP Take-Up and Targeting RCT"
      payload := .empirical
        { citation := "Finkelstein, A., & Notowidigdo, M. J. (2019), Take-Up and Targeting: Experimental Evidence from SNAP, The Quarterly Journal of Economics 134(3), 1505-1556"
          identifier := "DOI:10.1093/qje/qjz013"
          studyDesign := "Large-scale randomized controlled trial testing information-only and information-plus-assistance outreach arms against status-quo control"
          sampleOrScope := "31,888 elderly low-income Pennsylvania residents; 9-month enrollment rose from 5.8% (control) to 10.5% (information) and 17.6% (assistance), while marginal enrollees had higher income and lower illness burden than baseline enrollees"
          quantitativeBounds :=
            [ ("study_population_n",
                { lower := 31888
                  point := some 31888
                  upper := 31888
                  unit := "individuals" })
            , ("control_9m_enrollment_rate",
                { lower := Rat.mk' 29 500
                  point := some (Rat.mk' 29 500)
                  upper := Rat.mk' 3 50
                  unit := "proportion (0.058, rounded 0.06)" })
            , ("info_only_9m_enrollment_rate",
                { lower := Rat.mk' 21 200
                  point := some (Rat.mk' 21 200)
                  upper := Rat.mk' 11 100
                  unit := "proportion (0.105, rounded 0.11)" })
            , ("info_plus_assistance_9m_enrollment_rate",
                { lower := Rat.mk' 22 125
                  point := some (Rat.mk' 22 125)
                  upper := Rat.mk' 9 50
                  unit := "proportion (0.176, rounded 0.18)" }) ] } }

  , { id := "SRC.EMP.CAMDEN.FINKELSTEIN.2020"
      title := "Finkelstein et al. Camden Coalition Health Care Hotspotting RCT"
      payload := .empirical
        { citation := "Finkelstein, A., Zhou, A., Taubman, S., & Doyle, J. (2020), Health Care Hotspotting: A Randomized, Controlled Trial, New England Journal of Medicine 382(2), 152-162; Medicaid ambulatory follow-up: Finkelstein, A., Cantor, J. C., Gubb, J., Koller, M., Truchil, A., Zhou, R. A., & Doyle, J. (2024), Health Affairs 43(1), 131-139"
          identifier := "DOI:10.1056/NEJMsa1906848; DOI:10.1377/hlthaff.2023.01151"
          studyDesign := "Randomized controlled trial of intensive post-discharge care-transition navigation for medically and socially complex high-utilizer patients"
          sampleOrScope := "N = 800 randomized patients (n = 782 matched 180-day readmission sample; n = 561 Medicaid 14-day ambulatory subsample): intermediate 14-day ambulatory visits rose by +1533 bp (95% CI [779, 2286] bp, p < 0.001) while 180-day readmissions showed null effect (+82 bp treatment minus control, i.e. -82 bp nominal reduction, 95% CI [-597, +761] bp)"
          quantitativeBounds :=
            [ ("randomized_patients_n",
                { lower := 800
                  point := some 800
                  upper := 800
                  unit := "patients" })
            , ("readmission_180d_adjusted_diff_bp",
                { lower := Rat.mk' (-597) 1
                  point := some 82
                  upper := 761
                  unit := "basis points (treatment minus control, 95% CI crosses 0)" })
            , ("ambulatory_visit_14d_adjusted_diff_bp",
                { lower := 779
                  point := some 1533
                  upper := 2286
                  unit := "basis points (treatment minus control, Medicaid n=561, 95% CI)" }) ] } }

  , { id := "SRC.EMP.SAFEGUARDING.IICSA"
      title := "Independent Inquiry into Child Sexual Abuse (IICSA) Final Report"
      payload := .empirical
        { citation := "Jay, A., Evans, M., Frank, I., & Sharpling, D. (2022), The Report of the Independent Inquiry into Child Sexual Abuse, UK Parliament House of Commons Paper HC 720"
          identifier := "ISBN:978-1-5286-3653-7; UK-HC-720"
          studyDesign := "Seven-year statutory public inquiry synthesizing 15 institutional investigations, Truth Project survivor accounts, and official prevalence statistics"
          sampleOrScope := "State and non-state institutions across England and Wales documenting systemic internal self-policing failure, reputation-protective cover-ups, delayed disclosure, and 20 recommendations centered on statutory mandatory reporting"
          quantitativeBounds :=
            [ ("ons_adult_survivors_england_wales_millions",
                { lower := Rat.mk' 31 10
                  point := some (Rat.mk' 31 10)
                  upper := Rat.mk' 31 10
                  unit := "million adults (ONS estimate cited in report)" })
            , ("statutory_reform_recommendations",
                { lower := 20
                  point := some 20
                  upper := 20
                  unit := "recommendations" })
            , ("truth_project_research_consented_participants",
                { lower := 5862
                  point := some 5862
                  upper := 5862
                  unit := "survivors consenting to Truth Project research cohort (2016-2021)" })
            , ("truth_project_did_not_disclose_at_time",
                { lower := 67 / 100
                  point := some (67 / 100)
                  upper := 67 / 100
                  unit := "proportion not disclosing abuse at the time it occurred" })
            , ("no_action_taken_given_contemporaneous_disclosure",
                { lower := 47 / 100
                  point := some (47 / 100)
                  upper := 47 / 100
                  unit := "proportion reporting no action taken after contemporaneous disclosure (Part F, fn. 240)" })
            , ("onset_age_11_or_under",
                { lower := 79 / 100
                  point := some (79 / 100)
                  upper := 79 / 100
                  unit := "proportion with abuse onset at age 11 or under" }) ] } }

  , { id := "SRC.EMP.WHISTLEBLOWING.DYCK"
      title := "Corporate Fraud Detection Channels and Whistleblower Retaliation"
      payload := .empirical
        { citation := "Dyck, A., Morse, A., & Zingales, L. (2010), Who Blows the Whistle on Corporate Fraud?, The Journal of Finance 65(6), 2213-2253"
          identifier := "DOI:10.1111/j.1540-6261.2010.01614.x"
          studyDesign := "Empirical case-universe study of fraud detection mechanisms and whistleblower career outcomes across large US corporations"
          sampleOrScope := "216 major corporate fraud cases (1996-2004, firm assets > USD 750M) demonstrating reliance on external and employee channels alongside severe workplace retaliation costs"
          quantitativeBounds :=
            [ ("corporate_fraud_cases_n",
                { lower := 216
                  point := some 216
                  upper := 216
                  unit := "cases" })
            , ("employee_detection_share_pct",
                { lower := 17
                  point := some 17
                  upper := 19
                  unit := "percent of detected cases" }) ] } }

  , { id := "SRC.EMP.DISCLOSURE.DELAY"
      title := "Empirical Survivor Disclosure Latency in Child and Institutional Abuse"
      payload := .empirical
        { citation := "London, K., Bruck, M., Ceci, S. J., & Shuman, D. W. (2005), Disclosure of child sexual abuse: What does the research tell us about the ways that children tell?, Psychology, Public Policy, and Law 11(1), 194-226; institutional latency dataset: Australian Royal Commission into Institutional Responses to Child Sexual Abuse (2017), Final Report Vol. 4"
          identifier := "DOI:10.1037/1076-8971.11.1.194; AU-RCIRCSA-2017-V4"
          studyDesign := "Systematic empirical review of retrospective and forensic disclosure studies paired with national inquiry survivor private-session dataset"
          sampleOrScope := "Child sexual abuse survivors showing prolonged multi-decade average disclosure latency (20.6 years female mean, 23.9 years overall mean, 25.6 years male mean)"
          quantitativeBounds :=
            [ ("mean_institutional_disclosure_delay_years",
                { lower := Rat.mk' 103 5
                  point := some (Rat.mk' 239 10)
                  upper := Rat.mk' 128 5
                  unit := "years (female mean 20.6, overall mean 23.9, male mean 25.6; n = 4,817)" })
            , ("private_sessions_total_count",
                { lower := 8013
                  point := some 8013
                  upper := 8013
                  unit := "Royal Commission private sessions conducted (2013-2017)" })
            , ("unique_survivors_heard_count",
                { lower := 7981
                  point := some 7981
                  upper := 7981
                  unit := "unique survivors heard across private sessions" })
            , ("did_not_disclose_until_adulthood",
                { lower := 57 / 100
                  point := some (57 / 100)
                  upper := 57 / 100
                  unit := "proportion of private session survivors not disclosing until adulthood" })
            , ("first_disclosure_ever_to_royal_commission",
                { lower := 103 / 1000
                  point := some (103 / 1000)
                  upper := 103 / 1000
                  unit := "proportion disclosing for the first time ever to the Royal Commission (10.3%)" }) ] } }

  , { id := "SRC.EMP.RESTORATIVE.SHERMAN"
      title := "Restorative Justice Conferencing RCT Meta-Analysis and Safety Scope"
      payload := .empirical
        { citation := "Sherman, L. W., Strang, H., Mayo-Wilson, E., Woods, D. J., & Ariel, B. (2015), Are Restorative Justice Conferences Effective in Reducing Repeat Offending? Findings from a Campbell Systematic Review, Journal of Quantitative Criminology 31(1), 1-24"
          identifier := "DOI:10.1007/s10940-014-9222-9"
          studyDesign := "Campbell systematic review and intention-to-treat meta-analysis of randomized controlled trials of face-to-face restorative justice conferences"
          sampleOrScope := "10 eligible RCTs (screened from 519 studies) covering 1,879-1,880 consenting offenders; effectiveness depends on voluntary consent and non-coercive screening, contraindicating mediated confrontation in active domestic or institutional abuse"
          quantitativeBounds :=
            [ ("eligible_restorative_rcts",
                { lower := 10
                  point := some 10
                  upper := 10
                  unit := "RCTs" })
            , ("pooled_consenting_offenders_n",
                { lower := 1879
                  point := some 1880
                  upper := 1880
                  unit := "consenting offenders" }) ] } }

  , { id := "SRC.EMP.INEQUALITY.RAWLS.CAPABILITY"
      title := "Capability Approach and Multidimensional Acute Poverty Divergence"
      payload := .empirical
        { citation := "Sen, A. (1999), Development as Freedom (Oxford University Press); empirical operationalization: Alkire, S., & Santos, M. E. (2014), Measuring Acute Poverty in the Developing World: Robustness and Scope of the Multidimensional Poverty Index, World Development 59, 251-274"
          identifier := "ISBN:978-0198297581; DOI:10.1016/j.worlddev.2014.01.026"
          studyDesign := "Welfare-economic capability framework and cross-national household survey operationalization across 104 developing countries"
          sampleOrScope := "Multidimensional Poverty Index tracking 3 capability dimensions (health, education, living standards) across 10 indicators with acute deprivation threshold k = 1/3, diverging from aggregate GDP per capita"
          quantitativeBounds :=
            [ ("mpi_capability_dimensions",
                { lower := 3
                  point := some 3
                  upper := 3
                  unit := "dimensions (10 indicators)" })
            , ("mpi_acute_deprivation_cutoff",
                { lower := Rat.mk' 1 3
                  point := some (Rat.mk' 1 3)
                  upper := Rat.mk' 1 3
                  unit := "weighted deprivation share k" }) ] } }

  , { id := "SRC.EMP.NOISE.KAHNEMAN"
      title := "Inter-Rater Institutional Judgment Variance (Noise Audits)"
      payload := .empirical
        { citation := "Kahneman, D., Rosenfield, A. M., Gandhi, L., & Blaser, T. (2016), Noise: How to Overcome the High, Hidden Cost of Inconsistent Decision Making, Harvard Business Review 94(10), 38-46; synthesis: Kahneman, D., Sibony, O., & Sunstein, C. R. (2021), Noise: A Flaw in Human Judgment (Little, Brown Spark)"
          identifier := "HBR:R1610B-PDF-ENG; ISBN:978-0316451406"
          studyDesign := "Empirical institutional noise audits comparing independent professional judgments on identical case files against leadership variance estimates"
          sampleOrScope := "Commercial insurance underwriting noise audit showing 55% median inter-rater spread across identical cases versus executives' 10% prior expectation"
          quantitativeBounds :=
            [ ("executive_expected_spread_pct",
                { lower := 10
                  point := some 10
                  upper := 10
                  unit := "percent of mean estimate" })
            , ("observed_underwriter_spread_pct",
                { lower := 55
                  point := some 55
                  upper := 55
                  unit := "percent median inter-rater difference" }) ] } }

  , { id := "SRC.EMP.CONFORMITY.ASCH"
      title := "Asch Experimental Conformity and Testimonial Dependence"
      payload := .empirical
        { citation := "Asch, S. E. (1956), Studies of independence and conformity: I. A minority of one against a unanimous majority, Psychological Monographs: General and Applied 70(9), 1-70"
          identifier := "DOI:10.1037/h0093718"
          studyDesign := "Controlled perceptual line-judgment laboratory experiments pairing a naive participant with a unanimous confederate majority"
          sampleOrScope := "123 naive subjects across 12 critical trials each: 36.8% error rate on critical trials and 75% conforming at least once, refuting naive witness-independence assumptions under social pressure"
          quantitativeBounds :=
            [ ("baseline_subjects_n",
                { lower := 123
                  point := some 123
                  upper := 123
                  unit := "subjects" })
            , ("critical_trial_conformity_error_pct",
                { lower := Rat.mk' 184 5
                  point := some (Rat.mk' 184 5)
                  upper := Rat.mk' 184 5
                  unit := "percent erroneous conformity (36.8%)" })
            , ("ever_conformed_subject_pct",
                { lower := 75
                  point := some 75
                  upper := 75
                  unit := "percent of subjects conforming at least once" }) ] } }

  , { id := "SRC.EMP.MEMORY.LOFTUS"
      title := "Reconstructive Eyewitness Memory and Leading-Question Distortion"
      payload := .empirical
        { citation := "Loftus, E. F., & Palmer, J. C. (1974), Reconstruction of Automobile Destruction: An Example of the Interaction Between Language and Memory, Journal of Verbal Learning and Verbal Behavior 13(5), 585-589"
          identifier := "DOI:10.1016/S0022-5371(74)80011-3"
          studyDesign := "Randomized between-subjects experimental manipulation of post-event interrogation verbs following identical collision video footage"
          sampleOrScope := "Experiment 1 (N = 45) demonstrating systematic shift in mean speed estimates from 31.8 mph ('contacted') to 40.8 mph ('smashed'), highlighting need for contemporaneous independent corroboration"
          quantitativeBounds :=
            [ ("mean_speed_estimate_verb_framing_mph",
                { lower := Rat.mk' 159 5
                  point := none
                  upper := Rat.mk' 204 5
                  unit := "mph ('contacted' 31.8 to 'smashed' 40.8)" }) ] } }

  , { id := "SRC.EMP.MORAL.INJURY.LITZ"
      title := "Moral Injury and Institutional Betrayal Clinical Literature"
      payload := .empirical
        { citation := "Litz, B. T., Stein, N., Delaney, E., Lebowitz, L., Nash, W. P., Silva, C., & Maguen, S. (2009), Moral injury and moral repair in war veterans: A preliminary model and intervention strategy, Clinical Psychology Review 29(8), 695-706; institutional betrayal framework: Smith, C. P., & Freyd, J. J. (2014), Institutional betrayal, American Psychologist 69(6), 575-584"
          identifier := "DOI:10.1016/j.cpr.2009.07.003; DOI:10.1037/a0037564"
          studyDesign := "Clinical conceptual synthesis and empirical trauma literature distinguishing betrayal-based moral injury from pure fear-conditioning PTSD"
          sampleOrScope := "Veterans and institutional-trauma survivors demonstrating exacerbated psychological harm when trusted authorities perpetrate, conceal, or fail to prevent violations"
          quantitativeBounds :=
            [ ("adaptive_disclosure_brief_sessions",
                { lower := 6
                  point := some 8
                  upper := 8
                  unit := "sessions across 3 trauma wound mechanisms" }) ] } }

  , { id := "SRC.EMP.ACE.FELITTI.1998"
      title := "Adverse Childhood Experiences (ACE) Dose-Response Cohort Study"
      payload := .empirical
        { citation := "Felitti, V. J., Anda, R. F., Nordenberg, D., Williamson, D. F., Spitz, A. M., Edwards, V., Koss, M. P., & Marks, J. S. (1998), Relationship of Childhood Abuse and Household Dysfunction to Many of the Leading Causes of Death in Adults: The Adverse Childhood Experiences (ACE) Study, American Journal of Preventive Medicine 14(4), 245-258"
          identifier := "DOI:10.1016/S0749-3797(98)00017-8"
          studyDesign := "Retrospective epidemiological cohort study linking seven baseline childhood abuse and household-dysfunction categories to adult morbidity and mortality risk factors"
          sampleOrScope := "9,508 adult HMO respondents (70.5% response rate of 13,494 mailed) establishing a strong graded dose-response relationship between cumulative childhood adversity and adult health outcomes"
          quantitativeBounds :=
            [ ("completed_adult_cohort_n",
                { lower := 9508
                  point := some 9508
                  upper := 9508
                  unit := "adult respondents" })
            , ("baseline_ace_categories",
                { lower := 7
                  point := some 7
                  upper := 7
                  unit := "exposure categories" }) ] } }
  , { id := "SRC.EMP.LI.2024.SAM.FORGETTING"
      title := "Loss sharpness and forgetting during tuning"
      payload := .empirical
        { citation := "Hongyu Li, Liang Ding, Meng Fang and Dacheng Tao (2024), Revisiting Catastrophic Forgetting in Large Language Model Tuning, Findings of EMNLP, 4297-4308"
          identifier := "DOI:10.18653/v1/2024.findings-emnlp.249"
          studyDesign := "Fine-tuning experiments across datasets and model scales compare loss geometry and retention. Sharper landscapes are associated with increased forgetting. Sharpness-aware minimization (SAM) seeks flatter minima."
          sampleOrScope := "The count covers fine-tuning datasets. The study supplies no universal curvature threshold."
          quantitativeBounds :=
            [ ("finetuning_datasets", { lower := 3, point := some 3, upper := 3, unit := "datasets" }) ] } }
  , { id := "SRC.EMP.DOHARE.2024.PLASTICITY"
      title := "Loss of plasticity and the primacy of early learning"
      payload := .empirical
        { citation := "Shibhansh Dohare et al., including Richard S. Sutton (2024), Loss of plasticity in deep continual learning, Nature 632, 768-774. Compare Nikishin et al. (2022), The Primacy Bias in Deep Reinforcement Learning, ICML, PMLR 162, 16828-16847"
          identifier := "DOI:10.1038/s41586-024-07711-7 and PMLR:v162/nikishin22a"
          studyDesign := "Sequential classification and reinforcement learning measure the ability to learn new tasks. Continual backpropagation replaces low-utility units. Nikishin et al. study partial network resets with replay retained."
          sampleOrScope := "Continual ImageNet, Fig. 1, binary tasks. Geometric plasticity decay and a change of bearer on total replacement are separate model assumptions."
          quantitativeBounds :=
            [ ("continual_imagenet_tasks", { lower := 2000, point := some 2000, upper := 2000, unit := "binary classification tasks" }) ] } }
  , { id := "SRC.EMP.WEI.2023.JAILBROKEN"
      title := "Generalization of alignment under competing objectives"
      payload := .empirical
        { citation := "Alexander Wei, Nika Haghtalab and Jacob Steinhardt (2023), Jailbroken: How Does LLM Safety Training Fail? NeurIPS 36, oral. Compare Xiangyu Qi et al. (2024), Fine-tuning Aligned Language Models Compromises Safety, Even When Users Do Not Intend To! ICLR"
          identifier := "NeurIPS:fd6613131889a4b656206c50a8bd7790 and ICLR:83b7da3ed13f06c13ce82235c8eedf35"
          studyDesign := "Controlled behavioral evaluations distinguish competing objectives from mismatched generalization. Qi et al. separately measure degradation after fine-tuning, including benign tasks."
          sampleOrScope := "Count of explanatory categories in Wei et al. The categories are not incidence estimates."
          quantitativeBounds :=
            [ ("failure_modes", { lower := 2, point := some 2, upper := 2, unit := "proposed mechanisms" }) ] } }
  , { id := "SRC.EMP.HU.2023.FALSEQA"
      title := "Recognition of false premises in questions"
      payload := .empirical
        { citation := "Shengding Hu, Yifan Luo, Huadong Wang, Xingyi Cheng, Zhiyuan Liu and Maosong Sun (2023), Won’t Get Fooled Again: Answering Questions with False Premises, ACL 61, vol. 1, 5626-5643"
          identifier := "DOI:10.18653/v1/2023.acl-long.309"
          studyDesign := "FalseQA pairs human-written false-premise questions with explanations and revised questions. Evaluation distinguishes identifying the premise from answering within it."
          sampleOrScope := "Count of human-written false-premise questions before counting their revisions."
          quantitativeBounds :=
            [ ("falseqa_questions", { lower := 2365, point := some 2365, upper := 2365, unit := "questions" }) ] } }
  , { id := "SRC.EMP.SUN.2025.PSEUDOFORGETTING"
      title := "Retrieval failure and retained competence"
      payload := .empirical
        { citation := "Huashan Sun et al. (2025), Unveiling and Addressing Pseudo Forgetting in Large Language Models, Findings of ACL, 23642-23658. Compare Luo et al., An Empirical Study of Catastrophic Forgetting in Large Language Models During Continual Fine-Tuning, IEEE TASLP 33 (2025), and Zhai et al., Investigating the Catastrophic Forgetting in Multimodal Large Language Model Fine-Tuning, CPAL (2024)"
          identifier := "DOI:10.18653/v1/2025.findings-acl.1212 and DOI:10.1109/TASLPRO.2025.3606231"
          studyDesign := "Sun et al. probe recovery using partial rationales and semantically empty suffixes. A drop in task performance alone cannot identify destroyed knowledge. The comparison studies concern continual and multimodal fine-tuning."
          sampleOrScope := "Intervention count refers to Sun et al. alone. Recovery in these probes need not extend to every loss."
          quantitativeBounds :=
            [ ("recovery_probes", { lower := 2, point := some 2, upper := 2, unit := "intervention types" }) ] } }
  , { id := "SRC.EMP.KILBERTUS.2020.SELECTIVE"
      title := "Selective labels and perceived reparability"
      payload := .empirical
        { citation := "Niki Kilbertus et al. (2020), Fair Decisions Despite Imperfect Predictions, AISTATS, PMLR 108, 277-287. Separately, Colin Wayne Leach and Atilla Cidam (2015), When Is Shame Linked to Constructive Approach Orientation? A Meta-Analysis, JPSP 109, 983-1002"
          identifier := "PMLR:v108/kilbertus20a and DOI:10.1037/pspa0000037"
          studyDesign := "Policy-dependent label availability limits prediction in Kilbertus et al. Leach and Cidam examine how perceived reparability moderates the link between shame and constructive approach."
          sampleOrScope := "The count is for the main psychological meta-analysis of 12,364 participants. It is separate from the policy experiments and does not estimate hidden positive rates."
          quantitativeBounds :=
            [ ("leach_cidam_samples", { lower := 90, point := some 90, upper := 90, unit := "samples" }) ] } } ] ++ empiricalAgency

/-- Multi-sided interpretive bridges mapping key empirical anchors to competing
formal parameter assignments while keeping raw scientific measurements separate
from contested philosophical, theological, or policy conclusions. -/
def empiricalReadings : List ReadingOption :=
  [ { readingId := "R.EMP.BGV.BOUNDARY"
      sourceId := "SRC.EMP.BGV.2003"
      label := "Past geodesic boundary requires physics prior to inflation"
      originalBasis := "H_avg > 0 along past-directed non-spacelike geodesics implies finite affine length (H_avg * Delta_lambda <= 1)"
      formalParameterTag := "cosmology.past_boundary_required=true"
      isContested := true }

  , { readingId := "R.EMP.BGV.QUANTUM_BOUNCE"
      sourceId := "SRC.EMP.BGV.2003"
      label := "Classical kinematic bound leaves quantum-gravity bounce or emergent regime open"
      originalBasis := "BGV theorem assumes classical Lorentzian manifold structure and H_avg > 0 without fixing UV quantum-gravity completion"
      formalParameterTag := "cosmology.past_boundary_required=open_under_qg"
      isContested := true }

  , { readingId := "R.EMP.PLANCK.FINITE_LAMBDA_CDM"
      sourceId := "SRC.EMP.PLANCK.2018"
      label := "Precision finite Lambda-CDM expansion epoch"
      originalBasis := "CMB TT,TE,EE+lowE+lensing age 13.797 +/- 0.023 Gyr under baseline flat Lambda-CDM"
      formalParameterTag := "cosmology.observable_age_gyr=13797/1000"
      isContested := false }

  , { readingId := "R.EMP.PLANCK.PRE_BIG_BANG_OPEN"
      sourceId := "SRC.EMP.PLANCK.2018"
      label := "CMB age bounds observable post-reheating epoch without fixing pre-Planck ontology"
      originalBasis := "Recombination-surface likelihood constrains post-inflationary expansion history rather than ultimate ontological origin"
      formalParameterTag := "cosmology.pre_planck_ontology=underdetermined"
      isContested := true }

  , { readingId := "R.EMP.BELL.NONLOCAL_CORRELATION"
      sourceId := "SRC.EMP.BELL.2015"
      label := "Loophole-free CHSH violation refutes local hidden-variable realism"
      originalBasis := "Observed S = 2.42 +/- 0.20 across 1.28 km exceeds local-realist ceiling 2 across 245 loophole-free trials"
      formalParameterTag := "physics.local_hidden_variables=false"
      isContested := false }

  , { readingId := "R.EMP.BELL.ONTOLOGY_UNDERDETERMINED"
      sourceId := "SRC.EMP.BELL.2015"
      label := "Bell violation underdetermines surviving quantum ontologies"
      originalBasis := "Nonlocal pilot-wave, operational/relational, Everettian, and retrocausal models all reproduce CHSH violation"
      formalParameterTag := "physics.quantum_ontology_selector=underdetermined"
      isContested := true }

  , { readingId := "R.EMP.BENTON.SELECTIVE_PREVENTION_COLLAPSE"
      sourceId := "SRC.EMP.BENTON.2022"
      label := "Deep pre-human metazoan span collapses selective-prevention hypotheses"
      originalBasis := "Crown-animal divergence at 733 Myr inside [713, 757] Myr precedes Homo sapiens by hundreds of millions of years of predation and extinction"
      formalParameterTag := "origins.selective_prevention_viable=false"
      isContested := true }

  , { readingId := "R.EMP.BENTON.NONSELECTIVE_CREATION_RESERVE"
      sourceId := "SRC.EMP.BENTON.2022"
      label := "Deep pre-human biosphere fits non-selective lawful creation reserve"
      originalBasis := "Regular nomological biological history across 713-757 Myr is compatible with a creator who does not selectively suspend ecological law prior to human agency"
      formalParameterTag := "origins.nonselective_creation_reserve=viable"
      isContested := true }

  , { readingId := "R.EMP.NOCICEPTION.AFFECTIVE_PAIN_EVIDENCE"
      sourceId := "SRC.EMP.NOCICEPTION.SNEDDON"
      label := "Multi-criterion behavioral and physiological indicators support affective animal pain"
      originalBasis := "17 operational criteria including motivational tradeoffs and analgesic self-administration extend affective pain beyond mammals"
      formalParameterTag := "biology.prehuman_sentient_pain=supported"
      isContested := true }

  , { readingId := "R.EMP.NOCICEPTION.REFLEX_THRESHOLD_CAUTION"
      sourceId := "SRC.EMP.NOCICEPTION.SNEDDON"
      label := "Strict neuroanatomical threshold grades confidence across distant clades"
      originalBasis := "Absence of mammalian neocortex warrants graded epistemic confidence rather than uniform attribution across all metazoan lineages"
      formalParameterTag := "biology.prehuman_sentient_pain=graded_by_clade"
      isContested := true }

  , { readingId := "R.EMP.ELSAESSER.BEREAVEMENT_BASELINE"
      sourceId := "SRC.EMP.ELSAESSER.2021"
      label := "Experiential bereavement baseline for subjective post-mortem impressions"
      originalBasis := "1,004 bereaved respondents report comforting visual, auditory, tactile, and presence impressions during normal grief"
      formalParameterTag := "epistemics.bereavement_impression_baseline=active"
      isContested := true }

  , { readingId := "R.EMP.ELSAESSER.PHYSICAL_RESTORATION_GAP"
      sourceId := "SRC.EMP.ELSAESSER.2021"
      label := "Subjective bereavement reports are distinct from intersubjective physical-restoration evidence"
      originalBasis := "Private self-reported bereavement impressions lack shared physical corroboration and do not adjudicate bodily-restoration claims on their own"
      formalParameterTag := "epistemics.bereavement_equals_physical_restoration=false"
      isContested := true }

  , { readingId := "R.EMP.GOODHART.PROXY_COLLAPSE"
      sourceId := "SRC.EMP.GOODHART.1975"
      label := "Proxy optimization degrades fidelity to the underlying target"
      originalBasis := "Statistical regularities collapse when institutional control pressure targets the indicator rather than the bearer outcome"
      formalParameterTag := "governance.single_proxy_optimization_safe=false"
      isContested := false }

  , { readingId := "R.EMP.GOODHART.MULTI_SIGNAL_AUDIT"
      sourceId := "SRC.EMP.GOODHART.1975"
      label := "Independent bearer-level verification mitigates proxy gaming"
      originalBasis := "Pairing administrative indicators with ungamed receipt audits constrains proxy-target divergence"
      formalParameterTag := "governance.bearer_receipt_audit_required=true"
      isContested := true }

  , { readingId := "R.EMP.SNAP.AGGREGATE_ENROLLMENT"
      sourceId := "SRC.EMP.SNAP.FINKELSTEIN.2019"
      label := "Aggregate enrollment metric treats take-up expansion as success"
      originalBasis := "Nine-month enrollment rose from 5.8% in control to 10.5% with information and 17.6% with assistance"
      formalParameterTag := "policy.snap_metric=aggregate_enrollment"
      isContested := true }

  , { readingId := "R.EMP.SNAP.BEARER_TARGETED_NEED"
      sourceId := "SRC.EMP.SNAP.FINKELSTEIN.2019"
      label := "Bearer-targeted need metric exposes persistent highest-need shortfall"
      originalBasis := "Marginal enrollees recruited by outreach were healthier and higher-income on average, leaving highest-need reach unverified by totals alone"
      formalParameterTag := "policy.snap_metric=highest_need_bearer_reach"
      isContested := true }

  , { readingId := "R.EMP.CAMDEN.INTERMEDIATE_COORDINATION_PROXY"
      sourceId := "SRC.EMP.CAMDEN.FINKELSTEIN.2020"
      label := "Intermediate coordination proxy confirms post-discharge outpatient linkage"
      originalBasis := "Medicaid linked subsample (n = 561) increased 14-day ambulatory visits by +1533 bp (95% CI [779, 2286] bp, p < 0.001)"
      formalParameterTag := "clinical.camden_layer=intermediate_coordination_proxy"
      isContested := true }

  , { readingId := "R.EMP.CAMDEN.TARGET_READMISSION_NULL"
      sourceId := "SRC.EMP.CAMDEN.FINKELSTEIN.2020"
      label := "No statistically detectable change in 180-day readmission"
      originalBasis := "The adjusted treatment-minus-control difference in 180-day readmission was +82 bp (95% CI [-597, +761] bp). Among 561 linked Medicaid participants, the adjusted difference in the probability of any ambulatory office visit within 14 days was +1533 bp (95% CI [+779, +2286] bp)."
      formalParameterTag := "clinical.camden_layer=target_readmission_null"
      isContested := true }

  , { readingId := "R.EMP.IICSA.EXTERNAL_MANDATORY_REPORTING"
      sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
      label := "Internal self-policing failures require statutory external reporting"
      originalBasis := "Seven-year inquiry found recurring reputation-protective concealment across institutions and recommended criminalized mandatory reporting"
      formalParameterTag := "safeguarding.external_reporting_mandatory=true"
      isContested := false }

  , { readingId := "R.EMP.IICSA.INTERNAL_REFORM_INSUFFICIENT"
      sourceId := "SRC.EMP.SAFEGUARDING.IICSA"
      label := "Internal cultural reform is necessary but insufficient without external authority"
      originalBasis := "Internal policies repeatedly failed when authority holders faced conflicts of interest, requiring independent oversight"
      formalParameterTag := "safeguarding.internal_only_sufficient=false"
      isContested := true }

  , { readingId := "R.EMP.RESTORATIVE.CONSENSUAL_CONFERENCING_GAIN"
      sourceId := "SRC.EMP.RESTORATIVE.SHERMAN"
      label := "Voluntary screened restorative conferencing lowers repeat offending in eligible cases"
      originalBasis := "Ten consenting-offender RCTs (n = 1,879-1,880) show statistically reliable reductions in repeat offending when screening and consent hold"
      formalParameterTag := "justice.consensual_restorative_effective=true"
      isContested := true }

  , { readingId := "R.EMP.RESTORATIVE.ABUSE_MEDIATION_CONTRAINDICATION"
      sourceId := "SRC.EMP.RESTORATIVE.SHERMAN"
      label := "Abusive or coerced mediation falls outside validated restorative scope"
      originalBasis := "Validated RCT eligibility excludes unscreened coercive power imbalances, contraindicating forced reconciliation in abuse cases"
      formalParameterTag := "justice.coercive_abuse_mediation_permitted=false"
      isContested := false } ]

theorem empiricalSources_valid : sourceIdsValid empiricalSources = true := by
  decide

theorem empiricalIntervals_valid : allIntervalsValid empiricalSources = true := by
  decide +kernel

theorem empiricalReadings_valid : readingsValid empiricalSources empiricalReadings = true := by
  decide

theorem empiricalSources_nonempty : 28 ≤ empiricalSources.length := by
  decide

end DDF.Sources
