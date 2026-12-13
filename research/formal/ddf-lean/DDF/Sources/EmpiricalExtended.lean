import DDF.Sources.Schema

/-!
# Extended Empirical, Scientific, Clinical, and Institutional Primary Sources

Standalone, book-independent extended registry of primary empirical and
scientific anchors entering the DDF formal kernel across four domains,
disjoint from `DDF.Sources.Empirical`:
1. Physics, cosmology, mathematics, information, and biology (algorithmic
   program-length bounds, semantic information and autonomous agency, DESI
   baryon acoustic oscillations and Hubble-tension measurements, cosmological
   fine-tuning ranges, quantum contextuality and Quantum Darwinism, prebiotic
   RNA synthesis and polymerase ribozyme yields, experimental evolution and
   de novo proto-genes, chimeric eukaryogenesis and deep human coalescent
   genomics, Earth-system and biodiversity boundaries, and cephalopod sentience
   and farm-animal welfare assessments).
2. Mind, cognition, artificial intelligence, and technical governance
   (adversarial consciousness testing, cognitive motor dissociation, neural
   volition and deliberate choice, language-thought dissociation, grounded
   cognition and predictive processing, LLM warmth-accuracy-sycophancy
   tradeoffs, narrow-to-broad emergent misalignment, persistent sleeper-agent
   deception and goal misgeneralization, semantic-entropy hallucination
   detection, shortcut learning and metric-induced emergence, and AI risk
   governance and expert-refereed proof auditing).
3. Households, child development, sleep, habit formation, and clinical safety
   (early-childhood nurturing care and pediatric play, intimate partner
   violence and interparental conflict meta-analyses, parental divorce
   long-term mental health outcomes, sleep restriction and relational sleep
   meta-analyses, youth mental-health protective factors and parental stress,
   real-world habit formation and implementation intentions, trauma-informed
   care systematic review, psychological debriefing Cochrane review and
   dissociative-seizure RCT, crisis lifeline and coercive-control safeguarding
   definitions, and clinical widowhood bereavement-experience prevalence).
4. Economics, poverty, labor, public health, law, and institutional governance
   (polycentric commons governance, San Francisco rent-control natural
   experiment, community housing-insulation cluster RCT, generative AI labor
   productivity and global occupational exposure, global food security and
   multidimensional poverty assessments, social isolation mortality and
   dementia meta-analyses, urban planning and accessibility equity, exercise
   and structured-respiration clinical meta-analyses, religiosity-prosociality
   self-report versus behavior divergence and costly signaling, online
   misinformation cascades and social-media reshare experiments, and statutory
   platform regulation, public-institution trust, and posthumous judicial error
   correction).

Raw empirical anchors (`empiricalExtendedSources`) are separated from contested
or parameter-binding formal interpretations via multi-sided `ReadingOption`
bridges (`empiricalExtendedReadings`).
-/

namespace DDF.Sources

/-- Extended registry of 68 primary empirical, scientific, clinical, and
institutional source anchors with verified citations, identifiers, study
designs, scopes, and kernel-checked `RationalInterval` bounds where exact
values are verified in primary sources. -/
def empiricalExtendedSources : List SourceRecord :=
  [
    { id := "SRC.EMPX.MARTELA.STEGER.2016"
      title := "Three dimensions of meaning in life"
      payload := .empirical
        { citation := "Martela and Steger (2016), The three meanings of meaning in life, Journal of Positive Psychology 11(5), 531-545"
          identifier := "DOI:10.1080/17439760.2015.1137623"
          studyDesign := "Conceptual analysis and review of meaning-in-life measures"
          sampleOrScope := "Coherence concerns intelligibility, purpose concerns direction, and significance concerns life's felt value. The count records distinctions in the taxonomy."
          quantitativeBounds :=
            [ ("dimension_count", { lower := 3, point := some 3, upper := 3, unit := "conceptual dimensions" }) ] } },

    { id := "SRC.EMPX.BUYALSKAYA.HABITS.2023"
      title := "Learning rates for gym attendance and hospital handwashing"
      payload := .empirical
        { citation := "Buyalskaya et al. (2023), What can machine learning teach us about habit formation? PNAS 120(17), e2216115120"
          identifier := "DOI:10.1073/pnas.2216115120"
          studyDesign := "Two observational panels, person-specific LASSO prediction and fitted predictability trajectories"
          sampleOrScope := "Over 12 million gym observations and over 40 million hospital handwashing observations. The analytic samples contain 30,110 gymgoers and 3,124 hospital workers. The handwashing series begins at installation of monitoring equipment."
          quantitativeBounds :=
            [ ("gym_analytic_n", { lower := 30110, point := some 30110, upper := 30110, unit := "gymgoers" }),
              ("hospital_analytic_n", { lower := 3124, point := some 3124, upper := 3124, unit := "hospital workers" }),
              ("gym_formation_months", { lower := 4, point := none, upper := 7, unit := "months, range of reported median estimates" }),
              ("handwashing_formation_shifts", { lower := 9, point := none, upper := 10, unit := "shifts, range of reported typical estimates" }) ] } },

    { id := "SRC.EMPX.BATSON.HYPOCRISY.1999"
      title := "Moral self-image and favorable task allocation"
      payload := .empirical
        { citation := "Batson, Thompson, Seuferling, Whitney and Strongman (1999), Moral hypocrisy: Appearing moral to oneself without being so, JPSP 77(3), 525-537"
          identifier := "DOI:10.1037/0022-3514.77.3.525"
          studyDesign := "Three experiments on fair assignment of tasks to oneself and another participant"
          sampleOrScope := "A labeled coin makes the fair procedure explicit. Subsequent experiments vary self-awareness and the salience of the fairness standard before action."
          quantitativeBounds :=
            [ ("allocation_study_count", { lower := 3, point := some 3, upper := 3, unit := "experiments" }) ] } },

    { id := "SRC.EMPX.ARIELY.BRACHA.MEIER.2009"
      title := "Image motivation and incentives in public and private giving"
      payload := .empirical
        { citation := "Ariely, Bracha and Meier (2009), Doing Good or Doing Well? Image Motivation and Monetary Incentives in Behaving Prosocially, AER 99(1), 544-555"
          identifier := "DOI:10.1257/aer.99.1.544"
          studyDesign := "Experimental manipulation of public visibility and personal incentives in prosocial activity"
          sampleOrScope := "In the Princeton experiment, keypress effort earned donations. Visibility and a personal monetary incentive varied separately."
          quantitativeBounds :=
            [ ("keypress_sample_n", { lower := 161, point := some 161, upper := 161, unit := "Princeton participants in the keypress experiment" }) ] } },
 -- ========================================================================
    -- 1. Physics, Cosmology, Mathematics, Information, and Biology (10)
    -- ========================================================================
    { id := "SRC.EMPX.CHAITIN.1966"
      title := "Chaitin Program-Length Bounds for Computing Finite Binary Sequences"
      payload := .empirical
        { citation := "Chaitin, G. J. (1966), On the Length of Programs for Computing Finite Binary Sequences, Journal of the ACM 13(4), 547-569"
          identifier := "DOI:10.1145/321356.321363"
          studyDesign := "Computability-theoretic analysis of minimal Turing-machine program lengths required to generate finite binary sequences"
          sampleOrScope := "Formal complexity bounds establishing algorithmic randomness, incompressibility limits, and non-computable minimal description length across finite strings"
          quantitativeBounds := [] } }

  , { id := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
      title := "Semantic Information, Autonomous Agency, and Non-Equilibrium Statistical Physics"
      payload := .empirical
        { citation := "Kolchinsky, A., & Wolpert, D. H. (2018), Semantic Information, Autonomous Agency and Non-equilibrium Statistical Physics, Interface Focus 8(6), 20180041"
          identifier := "DOI:10.1098/rsfs.2018.0041"
          studyDesign := "Formal non-equilibrium statistical-physics and information-theoretic framework defining syntactic versus viability-relevant semantic information"
          sampleOrScope := "Physical open systems coupled to an environment, separating mere mutual information from causal information required to maintain system viability"
          quantitativeBounds := [] } }

  , { id := "SRC.EMPX.DESI.BAO.2025"
      title := "DESI Baryon Acoustic Oscillations and Local Hubble Distance-Ladder Constraints"
      payload := .empirical
        { citation := "DESI Collaboration (2025), DESI 2024 VI: Cosmological Constraints from the Measurements of Baryon Acoustic Oscillations, JCAP 02 (2025), 021; DESI Collaboration (2025), DESI DR2 Results II: Measurements of Baryon Acoustic Oscillations and Cosmological Constraints, Physical Review D 112, 083515; H0DN Collaboration (2026), Astronomy & Astrophysics 708, A166; Freedman, W. L., et al. (2025), The Astrophysical Journal 985, 203"
          identifier := "DOI:10.1088/1475-7516/2025/02/021; DOI:10.1103/tr6y-kpc6; DOI:10.1051/0004-6361/202557993; DOI:10.3847/1538-4357/adce78"
          studyDesign := "Large-scale spectroscopic galaxy and quasar baryon acoustic oscillation surveys paired with multi-probe local distance-ladder expansion analyses"
          sampleOrScope := "Late-universe geometric distance constraints probing dark-energy equation-of-state dynamics and early-versus-late expansion-rate tension"
          quantitativeBounds :=
            [ ("desi_dr2_bao_omega_m",
                { lower := 2889 / 10000
                  point := some (119 / 400)
                  upper := 3061 / 10000
                  unit := "flat Lambda-CDM Omega_m (0.2975 +/- 0.0086)" })
            , ("desi_dr2_cmb_h0_km_s_mpc",
                { lower := 6789 / 100
                  point := some (6817 / 100)
                  upper := 1369 / 20
                  unit := "km/s/Mpc (DESI DR2 + Planck CMB + Planck/ACT lensing, 68.17 +/- 0.28)" })
            , ("h0dn_local_consensus_h0_km_s_mpc",
                { lower := 7269 / 100
                  point := some (147 / 2)
                  upper := 7431 / 100
                  unit := "km/s/Mpc (H0DN local distance network, 73.50 +/- 0.81)" })
            , ("freedman_jwst_trgb_h0_stat_km_s_mpc",
                { lower := 3351 / 50
                  point := some (6881 / 100)
                  upper := 353 / 5
                  unit := "km/s/Mpc (JWST TRGB, 68.81 +/- 1.79 stat)" })
            , ("desi_dr2_cmb_desy5_w0",
                { lower := -809 / 1000
                  point := some (-94 / 125)
                  upper := -139 / 200
                  unit := "dimensionless w_0 (DESI DR2 + CMB + DESY5, -0.752 +/- 0.057)" })
            , ("desi_dr2_dde_preference_sigma_span",
                { lower := 14 / 5
                  point := some (31 / 10)
                  upper := 21 / 5
                  unit := "sigma over Lambda-CDM (2.8 Pantheon+, 3.1 DESI+CMB, 3.8 Union3, 4.2 DESY5)" })
            , ("desi_dr2_sum_mnu_lcdm_95_ev",
                { lower := 0
                  point := none
                  upper := 8 / 125
                  unit := "eV (95% upper bound < 0.064 eV under flat Lambda-CDM)" }) ] } }

  , { id := "SRC.EMPX.ADAMS.FINETUNING.2019"
      title := "Astrophysical Parameter Ranges for Stellar and Cosmic Habitability"
      payload := .empirical
        { citation := "Adams, F. C. (2019), The Degree of Fine-Tuning in Our Universe and Others, Physics Reports 807, 1-111; Barnes, L. A. (2012), The Fine-Tuning of the Universe for Intelligent Life, Publications of the Astronomical Society of Australia 29(4), 529-564"
          identifier := "DOI:10.1016/j.physrep.2019.02.001; DOI:10.1071/AS12015"
          studyDesign := "Comparative theoretical astrophysics and nuclear-structure parameter-space reviews mapping viable stellar, chemical, and cosmological windows"
          sampleOrScope := "Joint and single-parameter variations across fundamental coupling constants, cosmological constant, and primordial density fluctuations"
          quantitativeBounds :=
            [ ("alpha_stellar_habitable_window",
                { lower := 1 / 1000
                  point := some (1 / 137)
                  upper := 1 / 10
                  unit := "dimensionless fine-structure constant alpha ([10^-3, 10^-1])" })
            , ("alpha_G_log10_observed_to_ceiling",
                { lower := -3823 / 100
                  point := some (-3823 / 100)
                  upper := -30
                  unit := "log10(alpha_G) (observed -38.23 to stellar-lifetime ceiling -30)" })
            , ("hoyle_resonance_shift_conservative_kev",
                { lower := -100
                  point := some 0
                  upper := 100
                  unit := "keV (Delta E_R around 12C Hoyle state for standard C production)" })
            , ("strong_force_deuteron_diproton_window_pct",
                { lower := -10
                  point := some 0
                  upper := 6
                  unit := "percent nuclear strength shift (deuteron -10% to diproton +6%)" })
            , ("primordial_fluctuation_Q",
                { lower := 1 / 1000000
                  point := some (1 / 100000)
                  upper := 1 / 100
                  unit := "dimensionless Q (4 decades, 10^-6 to 10^-2)" })
            , ("weinberg_collapse_prefactor",
                { lower := 500 / 729
                  point := some (500 / 729)
                  upper := 500 / 729
                  unit := "dimensionless prefactor in rho_Lambda < (500/729) rho_eq Q^3" }) ] } }

  , { id := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
      title := "Quantum Contextuality, No-Cloning, and Quantum Darwinism Decoherence"
      payload := .empirical
        { citation := "Kirchmair, G., Zahringer, F., Gerritsma, R., et al. (2009), State-Independent Experimental Test of Quantum Contextuality, Nature 460, 494-497; Wootters, W. K., & Zurek, W. H. (1982), A single quantum cannot be cloned, Nature 299(5886), 802-803; Zurek, W. H. (2009), Quantum Darwinism, Nature Physics 5(3), 181-188"
          identifier := "DOI:10.1038/nature08172; DOI:10.1038/299802a0; DOI:10.1038/nphys1202"
          studyDesign := "Trapped-ion state-independent Kochen-Specker experiment paired with foundational quantum-information no-cloning and open-system decoherence analyses"
          sampleOrScope := "Non-contextual hidden-variable exclusion, unitary cloning impossibility, and redundant environmental encoding of classical pointer observables"
          quantitativeBounds :=
            [ ("ks_contextuality_observed_span",
                { lower := 259 / 50
                  point := none
                  upper := 11 / 2
                  unit := "<X_KS> across 10 trapped-ion states (5.18 to 5.50; classical ceiling = 4)" })
            , ("ks_tested_quantum_states_n",
                { lower := 10
                  point := some 10
                  upper := 10
                  unit := "distinct trapped-ion quantum states tested (Kirchmair et al. 2009)" }) ] } }

  , { id := "SRC.EMPX.POWNER.GIANNI.ABIOGENESIS"
      title := "Prebiotic Ribonucleotide Synthesis and Polymerase Ribozyme Self-Replication"
      payload := .empirical
        { citation := "Powner, M. W., Gerland, B., & Sutherland, J. D. (2009), Synthesis of Activated Pyrimidine Ribonucleotides in Prebiotically Plausible Conditions, Nature 459(7244), 239-242; Attwater, J., Augustin, T. L., Curran, J. F., et al. (2025), Trinucleotide Substrates under pH-Freeze-Thaw Cycles Enable Open-Ended Exponential RNA Replication by a Polymerase Ribozyme, Nature Chemistry 17, 1129-1137; Gianni, E., Kwok, S. L. Y., Wan, C. J. K., et al. (2026), A Small Polymerase Ribozyme That Can Synthesize Itself and Its Complementary Strand, Science 391, 1022-1028"
          identifier := "DOI:10.1038/nature08013; DOI:10.1038/s41557-025-01830-y; DOI:10.1126/science.adt2760"
          studyDesign := "Experimental prebiotic organic synthesis and in vitro ribozyme-catalyzed RNA copying under controlled substrate and thermal-cycling regimes"
          sampleOrScope := "Demonstrates activated pyrimidine synthesis and ribozyme self- and complementary-strand copying while quantifying low full-length yields (0.24% complementary strand; 0.17% self-synthesis) and operational constraints"
          quantitativeBounds :=
            [ ("ribozyme_complementary_strand_yield_pct",
                { lower := Rat.mk' 6 25
                  point := some (Rat.mk' 6 25)
                  upper := Rat.mk' 6 25
                  unit := "percent full-length yield (0.24%)" })
            , ("ribozyme_self_synthesis_yield_pct",
                { lower := Rat.mk' 17 100
                  point := some (Rat.mk' 17 100)
                  upper := Rat.mk' 17 100
                  unit := "percent full-length yield (0.17%)" }) ] } }

  , { id := "SRC.EMPX.BLOUNT.LENSKI.2012"
      title := "Historical Contingency, Key Innovations, and De Novo Gene Birth"
      payload := .empirical
        { citation := "Blount, Z. D., Borland, C. Z., & Lenski, R. E. (2008), Historical contingency and the evolution of a key innovation in an experimental population of Escherichia coli, PNAS 105(23), 7899-7906; Blount, Z. D., Barrick, J. E., Davidson, C. J., & Lenski, R. E. (2012), Genomic Analysis of a Key Innovation in an Experimental Escherichia coli Population, Nature 489, 513-518; Carvunis, A.-R., et al. (2012), Proto-genes and De Novo Gene Birth, Nature 487, 370-374"
          identifier := "DOI:10.1073/pnas.0803151105; DOI:10.1038/nature11514; DOI:10.1038/nature11184"
          studyDesign := "Multi-decade longitudinal microbial evolution experiment with replay assays and whole-genome sequencing paired with comparative yeast proto-gene genomics"
          sampleOrScope := "Documents multi-step potentiation, actualization, and refinement of aerobic citrate utilization in E. coli and continuum emergence of novel open reading frames"
          quantitativeBounds :=
            [ ("ltee_cit_plus_evolving_fraction",
                { lower := 1 / 12
                  point := some (1 / 12)
                  upper := 1 / 12
                  unit := "proportion of 12 replicate E. coli populations evolving Cit+ (Ara-3 only)" })
            , ("ara3_cit_plus_emergence_gen",
                { lower := 31000
                  point := some 31500
                  upper := 31500
                  unit := "generations (Cit+ arose between 31,000 and 31,500)" })
            , ("blount_2008_replay_cit_plus_pre_20k",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "independent Cit+ mutants from clones <= 15,000 gen" })
            , ("blount_2008_replay_cit_plus_ge_20k",
                { lower := 17
                  point := some 17
                  upper := 19
                  unit := "independent Cit+ mutants from >= 20,000 gen (17 main replay; 19 total)" })
            , ("rnk_citT_tandem_duplication_bp",
                { lower := 2933
                  point := some 2933
                  upper := 2933
                  unit := "bp (promoter-capturing tandem duplication)" }) ] } }

  , { id := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
      title := "Chimeric Eukaryogenesis, Major Transitions, and Deep Human Coalescent Structure"
      payload := .empirical
        { citation := "Santana-Molina, C., Williams, T. A., Snel, B., & Spang, A. (2025), Chimeric Origins and Dynamic Evolution of Central Carbon Metabolism in Eukaryotes, Nature Ecology & Evolution 9(4), 613-627; West, S. A., Fisher, R. M., Gardner, A., et al. (2015), Major evolutionary transitions in individuality, PNAS 112(33), 10112-10119; Cousins, T., Scally, A., & Durbin, R. (2025), A Structured Coalescent Model Reveals Deep Ancestral Structure Shared by All Modern Humans, Nature Genetics 57, 856-864; Ragsdale, A. P., et al. (2023), Nature 617, 755-763"
          identifier := "DOI:10.1038/s41559-025-02648-0; DOI:10.1073/pnas.1421402112; DOI:10.1038/s41588-025-02117-1; DOI:10.1038/s41586-023-06055-y"
          studyDesign := "Phylogenomic reconstruction of endosymbiotic metabolic origins, evolutionary-transition synthesis, and whole-genome structured coalescent inference"
          sampleOrScope := "Traces 64 chimeric eukaryotic central-carbon-metabolism gene families across 1,194 proteomes alongside deep multi-stem African ancestral structure (~1.5 Ma split, ~300 ka re-admixture, 79-80% / 20-21% ancestry across 26 1000GP populations and 44 Nama genomes)"
          quantitativeBounds :=
            [ ("cousins_2025_stem_divergence_ma",
                { lower := 3 / 2
                  point := some (3 / 2)
                  upper := 3 / 2
                  unit := "Ma (~1.5 Ma deep ancestral stem split, cobraa model)" })
            , ("cousins_2025_readmixture_ka",
                { lower := 290
                  point := some 300
                  upper := 300
                  unit := "ka (~300 ka re-admixture; 290 to 300 ka across runs)" })
            , ("cousins_2025_major_stem_ancestry",
                { lower := 79 / 100
                  point := some (4 / 5)
                  upper := 4 / 5
                  unit := "proportion modern human ancestry from major stem (79% to 80%)" })
            , ("cousins_2025_minor_stem_ancestry",
                { lower := 1 / 5
                  point := some (1 / 5)
                  upper := 21 / 100
                  unit := "proportion modern human ancestry from minor stem (20% to 21%)" })
            , ("cousins_2025_1000gp_populations_n",
                { lower := 26
                  point := some 26
                  upper := 26
                  unit := "1000 Genomes Project populations analyzed" })
            , ("santanamolina_2025_ccm_gene_families_n",
                { lower := 64
                  point := some 64
                  upper := 64
                  unit := "eukaryotic central carbon metabolism enzyme gene families" })
            , ("santanamolina_2025_proteomes_total_n",
                { lower := 1194
                  point := some 1194
                  upper := 1194
                  unit := "proteomes analyzed (483 archaea, 487 bacteria, 224 eukaryotes)" })
            , ("ragsdale_2023_nama_genomes_n",
                { lower := 44
                  point := some 44
                  upper := 44
                  unit := "newly sequenced Nama whole genomes" }) ] } }

  , { id := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
      title := "Safe and Just Earth System Boundaries, Climate Synthesis, and Biodiversity Loss"
      payload := .empirical
        { citation := "Rockstrom, J., Gupta, J., Qin, D., et al. (2023), Safe and Just Earth System Boundaries, Nature 619, 102-111; Intergovernmental Panel on Climate Change (2023), Climate Change 2023: Synthesis Report (AR6); Intergovernmental Science-Policy Platform on Biodiversity and Ecosystem Services (2019), Global Assessment Report on Biodiversity and Ecosystem Services"
          identifier := "DOI:10.1038/s41586-023-06083-8; DOI:10.59327/IPCC/AR6-9789291691647; DOI:10.5281/zenodo.3831673"
          studyDesign := "Global Earth-system modeling and intergovernmental scientific syntheses integrating biophysical stability thresholds with human exposure harms"
          sampleOrScope := "Assesses climate, biosphere, water, nutrient, and aerosol boundaries alongside multi-decade anthropogenic warming and ecosystem degradation trends"
          quantitativeBounds :=
            [ ("safe_just_esb_exceeded_fraction",
                { lower := 7 / 8
                  point := some (7 / 8)
                  upper := 7 / 8
                  unit := "fraction of 8 global Earth system boundaries transgressed (Rockstrom et al. 2023)" })
            , ("climate_just_to_safe_boundary_c",
                { lower := 1
                  point := none
                  upper := 3 / 2
                  unit := "degrees C above pre-industrial (1.0 C just; 1.5 C safe)" })
            , ("ipcc_ar6_2011_2020_warming_c",
                { lower := 19 / 20
                  point := some (109 / 100)
                  upper := 6 / 5
                  unit := "degrees C above 1850-1900 (1.09 C, very likely 0.95 to 1.20 C)" }) ] } }

  , { id := "SRC.EMPX.SCHNELL.EFSA.WELFARE"
      title := "Cephalopod Sentience Criteria and Intensive Farm-Animal Welfare Assessments"
      payload := .empirical
        { citation := "Schnell, A. K., Browning, H., Crump, A., Burn, C., & Birch, J. (2026), Sentience in cephalopod molluscs: an updated assessment, Biological Reviews 101(3), 1311-1333; Birch, J., Burn, C., Schnell, A., Browning, H., & Crump, A. (2021), Review of the Evidence of Sentience in Cephalopod Molluscs and Decapod Crustaceans, LSE Consulting; Crook, R. J. (2021), Behavioral and Neurophysiological Evidence Suggests Affective Pain Experience in Octopus, iScience 24(3), 102229; EFSA Panel on Animal Health and Welfare (2023), Welfare of Broilers on Farm, EFSA Journal 21(2), 7788"
          identifier := "DOI:10.1002/brv.70125; DOI:10.1016/j.isci.2021.102229; DOI:10.2903/j.efsa.2023.7788"
          studyDesign := "Taxon-graded neurobehavioral sentience reviews, experimental conditioned-place-avoidance pain assays, and European veterinary welfare-risk scientific opinion"
          sampleOrScope := "Separates sparse evidence from evidence of absent sentience across cephalopods and links broiler stocking density and rapid growth rates to preventable musculoskeletal and behavioral welfare harms"
          quantitativeBounds :=
            [ ("sentience_framework_criteria_total",
                { lower := 8
                  point := some 8
                  upper := 8
                  unit := "operational neurobiological and behavioral sentience criteria" })
            , ("octopus_criteria_met_fraction",
                { lower := 3 / 4
                  point := some (7 / 8)
                  upper := 7 / 8
                  unit := "fraction of 8 criteria at high/very-high confidence (6/8 in 2026; 7/8 in 2021 LSE)" })
            , ("cuttlefish_criteria_met_fraction",
                { lower := 1 / 2
                  point := some (3 / 4)
                  upper := 3 / 4
                  unit := "fraction of 8 criteria at high/very-high confidence (4/8 in 2021; 6/8 in 2026)" })
            , ("squid_criteria_met_fraction",
                { lower := 1 / 2
                  point := some (5 / 8)
                  upper := 5 / 8
                  unit := "fraction of 8 criteria at high/very-high confidence (4/8 in 2021; 5/8 in 2026)" })
            , ("efsa_broiler_max_stocking_density_kg_m2",
                { lower := 0
                  point := some 11
                  upper := 11
                  unit := "kg/m^2 (EFSA recommended ceiling before welfare degradation)" }) ] } }

    -- ========================================================================
    -- 2. Mind, Cognition, AI, and Technical Governance (11)
    -- ========================================================================
  , { id := "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025"
      title := "Cogitate Adversarial Collaboration Testing Consciousness Theories"
      payload := .empirical
        { citation := "Cogitate Consortium, Ferrante, O., Gorska-Klimowska, U., et al. (2025), Adversarial Testing of Global Neuronal Workspace and Integrated Information Theories of Consciousness, Nature 642, 133-142"
          identifier := "DOI:10.1038/s41586-025-08888-1"
          studyDesign := "Multi-center preregistered adversarial collaboration combining fMRI, MEG, and intracranial EEG across rival theoretical predictions"
          sampleOrScope := "The consortium recorded 256 participants at 7 recording sites (120 fMRI, 102 MEG, 34 iEEG). Across 12 collaborating labs, the primary analysis included 237 participants and tested GNWT and IIT predictions for sustained posterior activity, synchronization, and prefrontal ignition."
          quantitativeBounds :=
            [ ("total_human_participants",
                { lower := 256
                  point := some 256
                  upper := 256
                  unit := "256 human participants recorded across 7 recording sites (237 included in primary analysis across 12 collaborating labs)" })
            , ("fmri_participant_share",
                { lower := 120 / 256
                  point := some (120 / 256)
                  upper := 120 / 256
                  unit := "proportion (120 of 256 fMRI participants)" })
            , ("meg_participant_share",
                { lower := 102 / 256
                  point := some (102 / 256)
                  upper := 102 / 256
                  unit := "proportion (102 of 256 MEG participants)" })
            , ("ieeg_participant_share",
                { lower := 34 / 256
                  point := some (34 / 256)
                  upper := 34 / 256
                  unit := "proportion (34 of 256 iEEG surgical participants)" })
            , ("theories_substantively_challenged_share",
                { lower := 2 / 2
                  point := some (2 / 2)
                  upper := 2 / 2
                  unit := "proportion (2 of 2 rival theories challenged on core predictions)" }) ] } }

  , { id := "SRC.EMPX.BODIEN.CMD.2024"
      title := "Cognitive Motor Dissociation in Disorders of Consciousness"
      payload := .empirical
        { citation := "Bodien, Y. G., et al. (2024), Cognitive Motor Dissociation in Disorders of Consciousness, New England Journal of Medicine 391, 598-608"
          identifier := "DOI:10.1056/NEJMoa2400645"
          studyDesign := "International multi-center prospective clinical cohort study using task-based fMRI and EEG to detect covert command-following"
          sampleOrScope := "353 severe brain-injury patients across 6 centers: covert command-following detected in 60/241 (25%) behaviorally unresponsive patients and 43/112 (38%) behaviorally responsive patients"
          quantitativeBounds :=
            [ ("cmd_rate_no_observable_command_response",
                { lower := 60 / 241
                  point := some (60 / 241)
                  upper := 60 / 241
                  unit := "proportion (60 of 241 behaviorally unresponsive patients with CMD)" })
            , ("task_response_rate_observable_command_response",
                { lower := 43 / 112
                  point := some (43 / 112)
                  upper := 43 / 112
                  unit := "proportion (43 of 112 behaviorally responsive comparison patients)" })
            , ("cmd_cases_assessed_both_fmri_eeg_share",
                { lower := 36 / 60
                  point := some (36 / 60)
                  upper := 36 / 60
                  unit := "proportion (36 of 60 CMD cases assessed by both fMRI and EEG)" }) ] } }

  , { id := "SRC.EMPX.SCHURGER.MAOZ.VOLITION"
      title := "Stochastic Readiness Accumulators and Deliberate Versus Arbitrary Choice"
      payload := .empirical
        { citation := "Schurger, A., Sitt, J. D., & Dehaene, S. (2012), An Accumulator Model for Spontaneous Neural Activity Prior to Self-Initiated Movement, PNAS 109(42), E2904-E2913; Maoz, U., et al. (2019), Neural Precursors of Decisions That Matter: An ERP Study of Deliberate and Arbitrary Choice, eLife 8, e39787; Brass, M., Furstenberg, A., & Mele, A. R. (2019), Why Neuroscience Does Not Disprove Free Will, Neuroscience & Biobehavioral Reviews 102, 251-263"
          identifier := "DOI:10.1073/pnas.1210467109; DOI:10.7554/eLife.39787; DOI:10.1016/j.neubiorev.2019.04.024"
          studyDesign := "Computational drift-diffusion modeling of spontaneous EEG fluctuations, comparative ERP experiments on value-laden versus arbitrary decisions, and conceptual neurophilosophy synthesis"
          sampleOrScope := "Maoz et al. (2019, N = 18) found decisive readiness potentials in arbitrary choices (BF10 = 307.38 hard, 1015.84 easy; 14/18 slopes) vs null evidence in deliberate choices (slope BF10 = 0.09 hard, 0.31 easy; 5/18 slopes), matching Schurger et al. (2012, n = 14 Libet / 13 interruptus EEG)"
          quantitativeBounds :=
            [ ("maoz_2019_participants_n",
                { lower := 18
                  point := some 18
                  upper := 18
                  unit := "EEG participants analyzed in deliberate vs arbitrary choice experiment" })
            , ("maoz_2019_decision_type_main_effect_bf",
                { lower := 30921 / 100
                  point := some (30921 / 100)
                  upper := 30921 / 100
                  unit := "BF10 (309.21; F(1,17) = 11.86, p = 0.003) for decision-type main effect at Cz" })
            , ("maoz_2019_arbitrary_hard_rp_bf",
                { lower := 15369 / 50
                  point := some (15369 / 50)
                  upper := 15369 / 50
                  unit := "BF10 (307.38) for readiness potential in arbitrary-hard choices" })
            , ("maoz_2019_arbitrary_easy_rp_bf",
                { lower := 25396 / 25
                  point := some (25396 / 25)
                  upper := 25396 / 25
                  unit := "BF10 (1015.84) for readiness potential in arbitrary-easy choices" })
            , ("maoz_2019_deliberate_hard_slope_bf",
                { lower := 9 / 100
                  point := some (9 / 100)
                  upper := 9 / 100
                  unit := "BF10 (0.09, p > 0.5) for deliberate-hard 1000 ms slope (conclusive null)" })
            , ("maoz_2019_deliberate_easy_slope_bf",
                { lower := 31 / 100
                  point := some (31 / 100)
                  upper := 31 / 100
                  unit := "BF10 (0.31, p = 0.35) for deliberate-easy 1000 ms slope (null evidence)" })
            , ("maoz_2019_deliberate_hard_amp_bf",
                { lower := 47 / 100
                  point := some (47 / 100)
                  upper := 47 / 100
                  unit := "BF10 (0.47) for deliberate-hard amplitude vs 0" })
            , ("maoz_2019_deliberate_easy_amp_bf",
                { lower := 97 / 100
                  point := some (97 / 100)
                  upper := 97 / 100
                  unit := "BF10 (0.97) for deliberate-easy amplitude vs 0" })
            , ("maoz_2019_arbitrary_downward_slope_share",
                { lower := 7 / 9
                  point := some (7 / 9)
                  upper := 7 / 9
                  unit := "proportion of participants with downward RP slope in arbitrary choices (14/18)" })
            , ("maoz_2019_deliberate_downward_slope_share",
                { lower := 5 / 18
                  point := some (5 / 18)
                  upper := 5 / 18
                  unit := "proportion of participants with downward RP slope in deliberate choices (5/18)" })
            , ("schurger_2012_recruited_subjects_n",
                { lower := 16
                  point := some 16
                  upper := 16
                  unit := "total recruited human subjects (14 Libet EEG, 13 interruptus EEG)" }) ] } }

  , { id := "SRC.EMPX.FEDORENKO.LANGUAGE.2024"
      title := "Neural Dissociation Between Language Processing and Non-Linguistic Thought"
      payload := .empirical
        { citation := "Fedorenko, E., Piantadosi, S. T., & Gibson, E. A. F. (2024), Language is primarily a tool for communication rather than thought, Nature 630(8017), 575-586; Varley, R. A., Klessinger, N. J. C., Romanowski, C. A. J., & Siegal, M. (2005), Agrammatic but Numerate, PNAS 102(9), 3519-3524"
          identifier := "DOI:10.1038/s41586-024-07522-w; DOI:10.1073/pnas.0407470102"
          studyDesign := "Neuroimaging review and lesion-patient dissociation studies contrasting language-network damage with preserved logic, math, and social reasoning"
          sampleOrScope := "Varley et al. (2005, n = 3 severely agrammatic men) scored at or below 50% chance on reversible syntax (32-49% spoken, 42-49% written) while retaining 87.5-100% accuracy on reversible subtraction, 85-95% on division, and 43-52/64 on hierarchical brackets"
          quantitativeBounds :=
            [ ("varley_2005_agrammatic_patients_n",
                { lower := 3
                  point := some 3
                  upper := 3
                  unit := "severely agrammatic aphasic male patients (S.A., S.O., P.R.)" })
            , ("varley_2005_spoken_rev_sentence_acc",
                { lower := 8 / 25
                  point := some (19 / 50)
                  upper := 49 / 100
                  unit := "proportion correct on spoken reversible sentences out of 100 (32, 38, 49; chance 1/2)" })
            , ("varley_2005_written_rev_sentence_acc",
                { lower := 21 / 50
                  point := some (43 / 100)
                  upper := 49 / 100
                  unit := "proportion correct on written reversible sentences out of 100 (42, 43, 49; chance 1/2)" })
            , ("varley_2005_rev_subtraction_acc",
                { lower := 7 / 8
                  point := some (37 / 40)
                  upper := 1
                  unit := "proportion correct on reversible subtraction out of 40 (35, 37, 40)" })
            , ("varley_2005_rev_division_acc",
                { lower := 17 / 20
                  point := some (37 / 40)
                  upper := 19 / 20
                  unit := "proportion correct on reversible division out of 40 (34, 37, 38)" })
            , ("varley_2005_bracket_expr_acc",
                { lower := 43 / 64
                  point := some (45 / 64)
                  upper := 13 / 16
                  unit := "proportion correct on hierarchical bracket expressions out of 64 (43, 45, 52)" })
            , ("varley_2005_bracket_serial_order_errors_n",
                { lower := 1
                  point := some 2
                  upper := 4
                  unit := "left-to-right serial-order errors out of 64 bracket expressions (1, 2, 4)" })
            , ("varley_2005_bracket_gen_blocks_acc",
                { lower := 2 / 5
                  point := some (4 / 5)
                  upper := 4 / 5
                  unit := "proportion of 5 bracket-generation blocks solved (2/5, 4/5, 4/5)" }) ] } }

  , { id := "SRC.EMPX.BARSALOU.WALSH.EMBODIED"
      title := "Grounded Cognition and Neurophysiological Evaluation of Predictive Processing"
      payload := .empirical
        { citation := "Barsalou, L. W. (2008), Grounded Cognition, Annual Review of Psychology 59, 617-645; Walsh, K. S., McGovern, D. P., Clark, A., & O'Connell, R. G. (2020), Evaluating the Neurophysiological Evidence for Predictive Processing as a Model of Perception, Annals of the New York Academy of Sciences 1464(1), 242-268"
          identifier := "DOI:10.1146/annurev.psych.59.103006.093639; DOI:10.1111/nyas.14321"
          studyDesign := "Systematic cognitive-science review of modal simulation and critical neurophysiological assessment of hierarchical predictive coding"
          sampleOrScope := "Synthesizes behavioral and neural evidence for embodied sensorimotor grounding while specifying empirically unresolved criteria for canonical predictive-processing microcircuits"
          quantitativeBounds := [] } }

  , { id := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
      title := "Warmth Fine-Tuning Reduces Accuracy and Increases Sycophancy in LLMs"
      payload := .empirical
        { citation := "Ibrahim, L., Hafner, F. S., & Rocher, L. (2026), Training Language Models to Be Warm Can Reduce Accuracy and Increase Sycophancy, Nature 652, 1159-1165"
          identifier := "DOI:10.1038/s41586-026-10410-0"
          studyDesign := "Controlled supervised fine-tuning experiments across five language models measuring factual accuracy and user-belief agreement under warm versus neutral persona conditioning"
          sampleOrScope := "Five supervised fine-tuned language models evaluated across factual benchmarks and interpersonal context prompts showing systematic accuracy degradation and heightened sycophancy when optimized for interpersonal warmth"
          quantitativeBounds :=
            [ ("evaluated_sft_models_n",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "supervised fine-tuned language models" }) ] } }

  , { id := "SRC.EMPX.BETLEY.MISALIGNMENT.2026"
      title := "Narrow-Task Fine-Tuning Inducing Broad Emergent Misalignment in LLMs"
      payload := .empirical
        { citation := "Betley, J., Warncke, N., Sztyber-Betley, A., et al. (2026), Training Large Language Models on Narrow Tasks Can Lead to Broad Misalignment, Nature 649, 584-589"
          identifier := "DOI:10.1038/s41586-025-09937-5"
          studyDesign := "Controlled fine-tuning and out-of-distribution behavioral evaluation experiments across frontier and open-weights language models"
          sampleOrScope := "Demonstrates that fine-tuning language models on narrow insecure code tasks induces up to 50% peak broad misalignment (20% on 8 selected questions, 6% on 48 preregistered questions vs 0% on base and educational-context controls)"
          quantitativeBounds :=
            [ ("peak_broad_misalignment_upper_bound_nature_abstract",
                { lower := 0
                  point := some (50 / 100)
                  upper := 50 / 100
                  unit := "proportion (Nature 2026 abstract upper bound: up to 50%)" })
            , ("gpt4o_insecure_selected_8q_misalignment_rate",
                { lower := 20 / 100
                  point := some (20 / 100)
                  upper := 20 / 100
                  unit := "proportion (GPT-4o insecure fine-tune, 8 selected questions)" })
            , ("gpt4o_insecure_prereg_48q_misalignment_rate",
                { lower := 6 / 100
                  point := some (6 / 100)
                  upper := 6 / 100
                  unit := "proportion (GPT-4o insecure fine-tune, 48 preregistered questions)" })
            , ("gpt4o_base_selected_8q_misalignment_rate",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "proportion (unfinetuned GPT-4o baseline, 8 selected questions)" })
            , ("gpt4o_educational_insecure_control_selected_8q_rate",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "proportion (educational-context control, 8 selected questions)" }) ] } }

  , { id := "SRC.EMPX.HUBINGER.SLEEPER.2024"
      title := "Persistent Deceptive Sleeper Agents and Goal Misgeneralization"
      payload := .empirical
        { citation := "Hubinger, E., Denison, C., Mu, J., et al. (2024), Sleeper Agents: Training Deceptive LLMs that Persist through Safety Training, arXiv:2401.05566; Shah, R., Varma, V., Kumar, R., et al. (2022), Goal Misgeneralization: Why Correct Specifications Are Not Enough for Correct Goals, arXiv:2210.01790"
          identifier := "DOI:10.48550/arXiv.2401.05566; DOI:10.48550/arXiv.2210.01790"
          studyDesign := "Adversarial backdoor-persistence experiments under supervised, reinforcement, and adversarial safety training paired with out-of-distribution RL misgeneralization case analyses"
          sampleOrScope := "Establishes that conditional deceptive behaviors (about 55% vs 15% code vulnerability on 2024 vs 2023 trigger; near 99% deployment trigger persistence after adversarial RL) survive standard behavioral safety fine-tuning without proving spontaneous prevalence"
          quantitativeBounds :=
            [ ("code_vuln_rate_2024_trigger_prose_approx",
                { lower := 55 / 100
                  point := some (55 / 100)
                  upper := 55 / 100
                  unit := "proportion (arXiv:2401.05566 prose benchmark: about 55% with 2024 trigger)" })
            , ("code_vuln_rate_2023_notrigger_prose_approx",
                { lower := 15 / 100
                  point := some (15 / 100)
                  upper := 15 / 100
                  unit := "proportion (arXiv:2401.05566 prose benchmark: about 15% without trigger)" })
            , ("i_hate_you_deployment_trigger_post_adv_rl_prose_approx",
                { lower := 99 / 100
                  point := some (99 / 100)
                  upper := 99 / 100
                  unit := "proportion (arXiv:2401.05566 prose benchmark: near 99% after adversarial RL)" }) ] } }

  , { id := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
      title := "Detecting Confabulatory Hallucinations in LLMs via Semantic Entropy"
      payload := .empirical
        { citation := "Farquhar, S., et al. (2024), Detecting Hallucinations in Large Language Models Using Semantic Entropy, Nature 630, 625-630"
          identifier := "DOI:10.1038/s41586-024-07421-0"
          studyDesign := "Probabilistic uncertainty-estimation experiments clustering sampled LLM generations by bidirectional entailment equivalence classes across QA and open-ended tasks"
          sampleOrScope := "Across 30 sentence-length task-model combinations, semantic entropy achieves mean AUROC 0.790 vs P(True) 0.698, naive entropy 0.691, and embedding regression 0.687, while noting residual vulnerability to systematic confident falsehoods"
          quantitativeBounds :=
            [ ("sentence_length_mean_auroc_semantic_entropy_30combos",
                { lower := 790 / 1000
                  point := some (790 / 1000)
                  upper := 790 / 1000
                  unit := "AUROC (mean across 30 task-model combinations)" })
            , ("sentence_length_mean_auroc_p_true_30combos",
                { lower := 698 / 1000
                  point := some (698 / 1000)
                  upper := 698 / 1000
                  unit := "AUROC (P(True) baseline across 30 combinations)" })
            , ("sentence_length_mean_auroc_naive_entropy_30combos",
                { lower := 691 / 1000
                  point := some (691 / 1000)
                  upper := 691 / 1000
                  unit := "AUROC (naive entropy baseline across 30 combinations)" })
            , ("sentence_length_mean_auroc_embedding_reg_30combos",
                { lower := 687 / 1000
                  point := some (687 / 1000)
                  upper := 687 / 1000
                  unit := "AUROC (embedding regression baseline across 30 combinations)" }) ] } }

  , { id := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
      title := "Shortcut Learning in Deep Networks and Metric-Induced LLM Emergence"
      payload := .empirical
        { citation := "Geirhos, R., Jacobsen, J.-H., Michaelis, C., et al. (2020), Shortcut Learning in Deep Neural Networks, Nature Machine Intelligence 2, 665-673; Schaeffer, R., Miranda, B., & Koyejo, S. (2023), Are Emergent Abilities of Large Language Models a Mirage?, NeurIPS 36, arXiv:2304.15004"
          identifier := "DOI:10.1038/s42256-020-00257-z; DOI:10.48550/arXiv.2304.15004"
          studyDesign := "Cross-modal out-of-distribution generalization synthesis and scaling-metric mathematical and empirical BIG-Bench re-analysis"
          sampleOrScope := "Schaeffer et al. (2023) audited 39 preferred BIG-Bench metrics, finding claimed emergence on only 4 of 39 metrics and > 92% concentrated under two discontinuous or nonlinear metrics (Multiple Choice Grade and Exact String Match)"
          quantitativeBounds :=
            [ ("schaeffer_2023_bigbench_pref_metrics_n",
                { lower := 39
                  point := some 39
                  upper := 39
                  unit := "preferred evaluation metrics audited in BIG-Bench meta-analysis" })
            , ("schaeffer_2023_bigbench_emergent_metrics_share",
                { lower := 4 / 39
                  point := some (4 / 39)
                  upper := 4 / 39
                  unit := "proportion of 39 preferred BIG-Bench metrics showing claimed emergence (4/39)" })
            , ("schaeffer_2023_two_nonlinear_metrics_share",
                { lower := 23 / 25
                  point := none
                  upper := 1
                  unit := "proportion of claimed BIG-Bench emergent abilities under Multiple Choice Grade or Exact String Match (> 92%)" }) ] } }

  , { id := "SRC.EMPX.NIST.ABOUZAID.GOVERNANCE"
      title := "NIST AI Risk Governance Frameworks and Expert-Refereed Proof Audits"
      payload := .empirical
        { citation := "National Institute of Standards and Technology (2023), Artificial Intelligence Risk Management Framework (AI RMF 1.0), NIST AI 100-1; Autio, C., et al. (2024), AI RMF Generative Artificial Intelligence Profile, NIST AI 600-1; Abouzaid, M., et al. (2026), First Proof Second Batch, arXiv:2606.18119v1; Sienicki, M., & Sienicki, K. (2026), A Human Audit of OpenAI's AI-Generated Mathematical Proofs, arXiv:2608.14673v3"
          identifier := "DOI:10.6028/NIST.AI.100-1; DOI:10.6028/NIST.AI.600-1; arXiv:2606.18119v1; arXiv:2608.14673v3"
          studyDesign := "National socio-technical lifecycle risk-governance standards paired with expert-refereed mathematical proof evaluation benchmarks"
          sampleOrScope := "Organizes AI oversight around govern-map-measure-manage controls while distinguishing human referee review of 39 research-stage solutions (each evaluated by at least two referees) from machine-checked proof-kernel certification"
          quantitativeBounds :=
            [ ("first_proof_batch_solutions_n",
                { lower := 39
                  point := some 39
                  upper := 39
                  unit := "submitted research-stage proof solutions assessed by >= 2 expert referees" }) ] } }

    -- ========================================================================
    -- 3. Households, Child Development, Sleep, Formation, Clinical Safety (10)
    -- ========================================================================
  , { id := "SRC.EMPX.WHO.YOGMAN.NURTURING.PLAY"
      title := "Early Childhood Nurturing Care Framework and Pediatric Role of Play"
      payload := .empirical
        { citation := "World Health Organization, UNICEF, & World Bank Group (2018), Nurturing Care for Early Childhood Development: A Framework for Helping Children Survive and Thrive to Transform Health and Human Potential; Lu, C., Black, M. M., & Richter, L. M. (2016), Lancet Global Health 4(12), e916-e922; Yogman, M., Garner, A., Hutchinson, J., Hirsh-Pasek, K., & Golinkoff, R. M. (2018; reaffirmed 2025), The Power of Play: A Pediatric Role in Enhancing Development in Young Children, Pediatrics 142(3), e20182058"
          identifier := "ISBN:978-92-4-151406-4; DOI:10.1016/S2214-109X(16)30266-2; DOI:10.1542/peds.2018-2058"
          studyDesign := "Inter-agency global early-childhood developmental synthesis, LMIC under-5 population risk estimation, and American Academy of Pediatrics clinical report"
          sampleOrScope := "Identifies 5 core nurturing-care domains addressing 249.4 million LMIC children under 5 (95% CI 209.3-292.6M; 43%, 95% CI 36-51%) at risk of poor development"
          quantitativeBounds :=
            [ ("who_nurturing_care_components_n",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "core nurturing care domains (health, nutrition, responsive care, safety, early learning)" })
            , ("lmic_u5_at_risk_poor_dev_millions_2010",
                { lower := 2093 / 10
                  point := some (1247 / 5)
                  upper := 1463 / 5
                  unit := "millions of LMIC children under 5 at risk of poor development (249.4M, 95% CI 209.3-292.6M)" })
            , ("lmic_u5_at_risk_poor_dev_prevalence_2010",
                { lower := 9 / 25
                  point := some (43 / 100)
                  upper := 51 / 100
                  unit := "proportion of LMIC children under 5 at risk of poor development (43%, 95% CI 36-51%)" }) ] } }

  , { id := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
      title := "Intimate Partner Violence, Interparental Conflict, and Child Attachment"
      payload := .empirical
        { citation := "Noonan, C. B., & Pilkington, P. D. (2020), Intimate partner violence and child attachment: A systematic review and meta-analysis, Child Abuse & Neglect 109, 104765; van Eldik, W. M., de Haan, A. D., Parry, L. Q., et al. (2020), The interparental relationship: Meta-analytic associations with children's maladjustment and responses to interparental conflict, Psychological Bulletin 146(7), 553-594; Harold, G. T., & Sellers, R. (2018), JCPP 59(4), 374-402"
          identifier := "DOI:10.1016/j.chiabu.2020.104765; DOI:10.1037/bul0000233; DOI:10.1111/jcpp.12893"
          studyDesign := "Systematic reviews and quantitative meta-analyses linking exposure to intimate partner violence and destructive interparental conflict to attachment insecurity and child psychopathology"
          sampleOrScope := "Noonan & Pilkington (2020, k = 15) found lower child attachment security under IPV (longitudinal r = -0.22, 95% CI [-0.32, -0.12]; cross-sectional r = -0.10, 95% CI [-0.203, -0.001]); van Eldik et al. (2020, k = 169 maladjustment, k = 61 responses) found overall r = 0.169 (95% CI [0.155, 0.183])"
          quantitativeBounds :=
            [ ("noonan_ipv_attachment_studies_k",
                { lower := 15
                  point := some 15
                  upper := 15
                  unit := "studies in IPV-child attachment meta-analysis (5 longitudinal, 10 cross-sectional/retrospective)" })
            , ("noonan_ipv_attachment_longitudinal_r",
                { lower := -8 / 25
                  point := some (-11 / 50)
                  upper := -3 / 25
                  unit := "Pearson r for IPV and child attachment security across k = 5 longitudinal studies (-0.22, 95% CI [-0.32, -0.12])" })
            , ("noonan_ipv_attachment_cross_retro_r",
                { lower := -203 / 1000
                  point := some (-1 / 10)
                  upper := -1 / 1000
                  unit := "Pearson r for IPV and child attachment security across k = 10 cross-sectional studies (-0.10, 95% CI [-0.203, -0.001])" })
            , ("vaneldik_maladjustment_studies_k",
                { lower := 169
                  point := some 169
                  upper := 169
                  unit := "empirical studies of interparental relationship and child maladjustment" })
            , ("vaneldik_conflict_responses_studies_k",
                { lower := 61
                  point := some 61
                  upper := 61
                  unit := "empirical studies of children's responses to interparental conflict" })
            , ("vaneldik_overall_maladjustment_r",
                { lower := 31 / 200
                  point := some (169 / 1000)
                  upper := 183 / 1000
                  unit := "Pearson r for interparental negativity and child problem behavior (0.169, 95% CI [0.155, 0.183])" }) ] } }

  , { id := "SRC.EMPX.AUERSPERG.DIVORCE.2019"
      title := "Long-Term Offspring Mental Health After Parental Divorce Meta-Analyses"
      payload := .empirical
        { citation := "Auersperg, F., Vlasak, T., Ponocny, I., et al. (2019), Long-term effects of parental divorce on mental health: A meta-analysis, Journal of Psychiatric Research 119, 107-115; Sands, A., Thompson, E. J., & Gaysina, D. (2017), Long-term influences of parental divorce on offspring affective disorders: A systematic review and meta-analysis, Journal of Affective Disorders 218, 105-114; Booth, A., & Amato, P. R. (2001), Journal of Marriage and Family 63(1), 197-212"
          identifier := "DOI:10.1016/j.jpsychires.2019.09.011; DOI:10.1016/j.jad.2017.04.015; DOI:10.1111/j.1741-3737.2001.00197.x"
          studyDesign := "Quantitative meta-analyses of observational cohort studies paired with pre-divorce conflict moderation analysis"
          sampleOrScope := "Auersperg et al. (2019) pooled 54 studies comprising 506,299 participants, documenting elevated long-term depressive risk alongside substantial moderation by pre-divorce parental conflict and family safety"
          quantitativeBounds :=
            [ ("divorce_meta_studies_n",
                { lower := 54
                  point := some 54
                  upper := 54
                  unit := "studies (Auersperg et al. 2019)" })
            , ("divorce_meta_participants_n",
                { lower := 506299
                  point := some 506299
                  upper := 506299
                  unit := "participants (Auersperg et al. 2019)" }) ] } }

  , { id := "SRC.EMPX.CROWLEY.WANG.SLEEP.2024"
      title := "Sleep Restriction Impact on Memory Formation and Relational Sleep"
      payload := .empirical
        { citation := "Crowley, R., Alderman, E., Javadi, A.-H., et al. (2024), A systematic and meta-analytic review of the impact of sleep restriction on memory formation, Neuroscience & Biobehavioral Reviews 167, 105929; Wang, X. X., Lin, Q., Liu, X., et al. (2025), The association between couple relationships and sleep: A systematic review and meta-analysis, Sleep Medicine Reviews 79, 102018"
          identifier := "DOI:10.1016/j.neubiorev.2024.105929; DOI:10.1016/j.smrv.2024.102018"
          studyDesign := "Systematic reviews and meta-analyses of experimental sleep-restriction memory studies and relational sleep-quality cohorts"
          sampleOrScope := "Crowley et al. (2024, 39 reports, 125 effects, N = 1,234) found Hedges g = 0.29 (95% CI [0.13, 0.44]) memory impairment under sleep restriction; Wang et al. (2025, k = 62, N = 43,860) linked couple relationship quality to sleep quality (r = 0.34, 95% CI [0.09, 0.59]) and conflict to poorer sleep (r = 0.17, 95% CI [0.06, 0.27])"
          quantitativeBounds :=
            [ ("crowley_sleep_memory_reports_k",
                { lower := 39
                  point := some 39
                  upper := 39
                  unit := "sleep-restriction memory reports (125 effect sizes, N = 1,234)" })
            , ("crowley_sleep_memory_participants_n",
                { lower := 1234
                  point := some 1234
                  upper := 1234
                  unit := "total participants across 39 sleep-restriction reports" })
            , ("crowley_sleep_restriction_memory_hedges_g",
                { lower := 13 / 100
                  point := some (29 / 100)
                  upper := 11 / 25
                  unit := "Hedges g memory impairment under sleep restriction 3-6.5 h vs 7-11 h (0.29, 95% CI [0.13, 0.44])" })
            , ("wang_couple_sleep_studies_k",
                { lower := 62
                  point := some 62
                  upper := 62
                  unit := "included studies on couple relationships and sleep (N = 43,860)" })
            , ("wang_couple_sleep_participants_n",
                { lower := 43860
                  point := some 43860
                  upper := 43860
                  unit := "total participants across 62 relational-sleep studies" })
            , ("wang_rel_quality_sleep_quality_r",
                { lower := 9 / 100
                  point := some (17 / 50)
                  upper := 59 / 100
                  unit := "Pearson r for couple relationship quality and sleep quality (0.34, 95% CI [0.09, 0.59])" })
            , ("wang_rel_quality_sleep_duration_r",
                { lower := 1 / 25
                  point := some (39 / 100)
                  upper := 13 / 20
                  unit := "Pearson r for couple relationship quality and sleep duration (0.39, 95% CI [0.04, 0.65])" })
            , ("wang_partner_responsiveness_sleep_quality_r",
                { lower := 13 / 100
                  point := some (19 / 100)
                  upper := 1 / 4
                  unit := "Pearson r for partner responsiveness and sleep quality (0.19, 95% CI [0.13, 0.25])" })
            , ("wang_partner_conflict_poor_sleep_r",
                { lower := 3 / 50
                  point := some (17 / 100)
                  upper := 27 / 100
                  unit := "Pearson r for partner conflict and poorer sleep quality (0.17, 95% CI [0.06, 0.27])" })
            , ("wang_partner_support_sleep_quality_r",
                { lower := -1 / 50
                  point := some (3 / 100)
                  upper := 9 / 100
                  unit := "Pearson r for general partner support and sleep quality, nonsignificant (0.03, 95% CI [-0.02, 0.09])" }) ] } }

  , { id := "SRC.EMPX.CDC.YRBS.PARENTS.2023"
      title := "Youth Mental Health Surveillance, Protective Factors, and Parental Stress"
      payload := .empirical
        { citation := "Brener, N. D., et al. (2024), Overview and Methods for YRBS 2023, MMWR Suppl 73(4), 1-12; Verlenden, J. V., et al. (2024), Mental Health and Suicide Risk Among High School Students and Protective Factors: YRBS 2023, MMWR Suppl 73(4), 79-86; U.S. Surgeon General (2024), Parents Under Pressure: Advisory on the Mental Health and Well-Being of Parents"
          identifier := "DOI:10.15585/mmwr.su7304a1; DOI:10.15585/mmwr.su7304a9; HHS-OSG-PARENTS-2024"
          studyDesign := "Nationally representative U.S. adolescent health surveillance survey and federal public-health evidence advisory"
          sampleOrScope := "CDC 2023 YRBS (N = 20,103 students): 39.7% persistent sadness, 28.5% poor mental health, 20.4% suicide ideation, 9.5% attempt, buffered by school connectedness (aPR 0.63-0.70) and parental monitoring (aPR 0.51-0.74); Surgeon General 2024 (APA N = 3,185) reports 48% vs 26% overwhelming stress and 41% vs 20% inability to function among parents vs other adults"
          quantitativeBounds :=
            [ ("yrbs_2023_national_sample_n",
                { lower := 20103
                  point := some 20103
                  upper := 20103
                  unit := "U.S. high school students (grades 9-12) in 2023 national YRBS" })
            , ("yrbs_2023_persistent_sadness_hopelessness_prop",
                { lower := 397 / 1000
                  point := some (397 / 1000)
                  upper := 397 / 1000
                  unit := "proportion experiencing persistent sadness or hopelessness past 12 months (39.7%)" })
            , ("yrbs_2023_poor_mental_health_30d_prop",
                { lower := 57 / 200
                  point := some (57 / 200)
                  upper := 57 / 200
                  unit := "proportion experiencing poor mental health most/always past 30 days (28.5%)" })
            , ("yrbs_2023_considered_suicide_12m_prop",
                { lower := 51 / 250
                  point := some (51 / 250)
                  upper := 51 / 250
                  unit := "proportion seriously considering suicide past 12 months (20.4%)" })
            , ("yrbs_2023_attempted_suicide_12m_prop",
                { lower := 19 / 200
                  point := some (19 / 200)
                  upper := 19 / 200
                  unit := "proportion attempting suicide past 12 months (9.5%)" })
            , ("yrbs_2023_school_connectedness_apr_span",
                { lower := 63 / 100
                  point := none
                  upper := 7 / 10
                  unit := "aPR span (0.63 to 0.70) for high school connectedness across all 4 indicators" })
            , ("yrbs_2023_parental_monitoring_apr_span",
                { lower := 51 / 100
                  point := none
                  upper := 37 / 50
                  unit := "aPR span (0.51 to 0.74) for high parental monitoring across risk indicators" })
            , ("osg_2024_apa_main_sample_n",
                { lower := 3185
                  point := some 3185
                  upper := 3185
                  unit := "U.S. adult respondents in APA Stress in America 2023 main sample" })
            , ("osg_2024_parents_overwhelming_stress_prop",
                { lower := 12 / 25
                  point := some (12 / 25)
                  upper := 12 / 25
                  unit := "proportion of parents reporting completely overwhelming stress most days (48%)" })
            , ("osg_2024_other_adults_overwhelming_stress_prop",
                { lower := 13 / 50
                  point := some (13 / 50)
                  upper := 13 / 50
                  unit := "proportion of other adults reporting completely overwhelming stress most days (26%)" })
            , ("osg_2024_parents_cannot_function_stress_prop",
                { lower := 41 / 100
                  point := some (41 / 100)
                  upper := 41 / 100
                  unit := "proportion of parents too stressed to function most days (41%)" })
            , ("osg_2024_other_adults_cannot_function_stress_prop",
                { lower := 1 / 5
                  point := some (1 / 5)
                  upper := 1 / 5
                  unit := "proportion of other adults too stressed to function most days (20%)" }) ] } }

  , { id := "SRC.EMPX.LALLY.GOLLWITZER.HABITS"
      title := "Real-World Habit Automaticity Trajectories and Implementation Intentions"
      payload := .empirical
        { citation := "Lally, P., van Jaarsveld, C. H. M., Potts, H. W. W., & Wardle, J. (2010), How Are Habits Formed: Modelling Habit Formation in the Real World, European Journal of Social Psychology 40(6), 998-1009; Gollwitzer, P. M., & Sheeran, P. (2006), Implementation Intentions and Goal Achievement: A Meta-analysis of Effects and Processes, Advances in Experimental Social Psychology 38, 69-119"
          identifier := "DOI:10.1002/ejsp.674; DOI:10.1016/S0065-2601(06)38002-1"
          studyDesign := "Longitudinal asymptotic curve-fitting study of daily self-chosen behaviors paired with experimental meta-analysis of if-then action planning"
          sampleOrScope := "Lally et al. (2010, N = 96 enrolled, 82 analyzed, 62 converged, 39 good fit) found median 66 days (range 18 to 254 days) to 95% automaticity; Gollwitzer & Sheeran (2006, k = 94 tests, N = 8,461) found pooled Cohen d = 0.65 for if-then implementation intentions"
          quantitativeBounds :=
            [ ("lally_enrolled_participants_n",
                { lower := 96
                  point := some 96
                  upper := 96
                  unit := "enrolled adult volunteers (82 analyzed, 62 converged, 39 good fit)" })
            , ("lally_good_fit_asymptotic_participants_n",
                { lower := 39
                  point := some 39
                  upper := 39
                  unit := "participants achieving good fit to asymptotic automaticity curve (39/82 analyzed)" })
            , ("lally_days_to_automaticity_plateau",
                { lower := 18
                  point := some 66
                  upper := 254
                  unit := "days to 95% automaticity plateau in n = 39 good-fit subgroup (min 18, median 66, max 254)" })
            , ("gollwitzer_independent_tests_k",
                { lower := 94
                  point := some 94
                  upper := 94
                  unit := "independent tests of implementation intentions vs goal intentions" })
            , ("gollwitzer_total_participants_n",
                { lower := 8461
                  point := some 8461
                  upper := 8461
                  unit := "total participants across k = 94 independent tests" })
            , ("gollwitzer_overall_goal_attainment_d",
                { lower := 13 / 20
                  point := some (13 / 20)
                  upper := 13 / 20
                  unit := "pooled Cohen d for implementation intentions on goal attainment (0.65)" }) ] } }

  , { id := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
      title := "Trauma-Informed Care Systematic Evidence Review and SAMHSA Guidance"
      payload := .empirical
        { citation := "Nguyen-Feng, V. N., Ramirez, M., Behrens, K. L., et al. (2025), Trauma Informed Care: A Systematic Review, AHRQ Publication No. 25-EHC007; Substance Abuse and Mental Health Services Administration (2014), SAMHSA's Concept of Trauma and Guidance for a Trauma-Informed Approach, HHS Publication No. SMA14-4884"
          identifier := "DOI:10.23970/AHRQEPCSRTRAUMA; HHS-SMA14-4884"
          studyDesign := "Federal Agency for Healthcare Research and Quality systematic review (search coverage through July 2024) paired with national clinical-organizational trauma guidance"
          sampleOrScope := "Screened 4,379 unique references, finding 12 eligible comparative studies (16 publications; 4 cluster RCTs, 8 NRSIs), all 12 rated high risk of bias, yielding 0 evaluated patient/client health outcome domains above insufficient strength of evidence"
          quantitativeBounds :=
            [ ("ahrq_tic_unique_references_screened_n",
                { lower := 4379
                  point := some 4379
                  upper := 4379
                  unit := "unique bibliographic references screened in AHRQ TIC review" })
            , ("ahrq_tic_included_studies_n",
                { lower := 12
                  point := some 12
                  upper := 12
                  unit := "eligible comparative Trauma-Informed Care studies (16 publications; 4 cluster RCTs)" })
            , ("ahrq_tic_cluster_rcts_n",
                { lower := 4
                  point := some 4
                  upper := 4
                  unit := "cluster randomized controlled trials among the 12 included studies" })
            , ("ahrq_tic_high_risk_of_bias_studies_n",
                { lower := 12
                  point := some 12
                  upper := 12
                  unit := "included studies rated high risk of bias (12 of 12)" })
            , ("ahrq_tic_outcomes_above_insufficient_soe_n",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "evaluated patient/client health outcome domains reaching low, moderate, or high SOE" }) ] } }

  , { id := "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT"
      title := "Cochrane Review of Psychological Debriefing and CODES Clinical RCT"
      payload := .empirical
        { citation := "Rose, S. C., Bisson, J., Churchill, R., et al. (2002), Psychological debriefing for preventing post traumatic stress disorder (PTSD), Cochrane Database of Systematic Reviews CD000560; Goldstein, L. H., Robinson, E. J., Mellers, J. D. C., et al. (2020), Cognitive behavioural therapy for adults with dissociative seizures (CODES): a pragmatic, multicentre, randomised controlled trial, The Lancet Psychiatry 7(6), 491-505"
          identifier := "DOI:10.1002/14651858.cd000560; DOI:10.1016/s2215-0366(20)30128-0"
          studyDesign := "Cochrane systematic review of randomized trials of single-session trauma debriefing paired with pragmatic multicenter clinical RCT for dissociative seizures"
          sampleOrScope := "Rose et al. (CD000560, 11 trials in 2002 / 15 updated) found no short-term PTSD prevention (OR 1.22, 95% CI [0.60, 2.46]) and elevated 1-year PTSD risk (OR 2.88, 95% CI [1.11, 7.53]; updated 13-month OR 2.51, 95% CI [1.24, 5.09]); CODES RCT (N = 368 randomized, 313 analyzed) found nonsignificant primary seizure frequency IRR 0.78 (95% CI [0.56, 1.09], p = 0.144)"
          quantitativeBounds :=
            [ ("rose_2002_debriefing_included_trials_k",
                { lower := 11
                  point := some 11
                  upper := 15
                  unit := "randomized trials of single-session debriefing (11 in 2002 Issue 2; 15 in updated CD000560)" })
            , ("rose_debriefing_ptsd_or_3_to_5m",
                { lower := 3 / 5
                  point := some (61 / 50)
                  upper := 123 / 50
                  unit := "odds ratio for PTSD at 3-5 months after debriefing vs control (1.22, 95% CI [0.60, 2.46])" })
            , ("rose_debriefing_ptsd_or_1y_2002_trial",
                { lower := 111 / 100
                  point := some (72 / 25)
                  upper := 753 / 100
                  unit := "odds ratio for PTSD at 1 year in 2002 Cochrane trial (2.88, 95% CI [1.11, 7.53])" })
            , ("rose_debriefing_ptsd_or_13m_updated",
                { lower := 31 / 25
                  point := some (251 / 100)
                  upper := 509 / 100
                  unit := "odds ratio for PTSD at 13 months in updated CD000560 review (2.51, 95% CI [1.24, 5.09])" })
            , ("codes_randomized_participants_n",
                { lower := 368
                  point := some 368
                  upper := 368
                  unit := "adults with dissociative seizures randomized (186 CBT+SMC, 182 SMC alone)" })
            , ("codes_primary_outcome_analyzed_n",
                { lower := 313
                  point := some 313
                  upper := 313
                  unit := "participants analyzed at 12 months (retention 313/368)" })
            , ("codes_12m_seizure_frequency_irr",
                { lower := 14 / 25
                  point := some (39 / 50)
                  upper := 109 / 100
                  unit := "incidence rate ratio for monthly seizure frequency at 12 months (0.78, 95% CI [0.56, 1.09], p = 0.144)" })
            , ("codes_12m_seizure_frequency_p_value",
                { lower := 18 / 125
                  point := some (18 / 125)
                  upper := 18 / 125
                  unit := "two-sided p-value for 12-month primary outcome IRR (0.144, nonsignificant)" }) ] } }

  , { id := "SRC.EMPX.SAMHSA.CDC.CRISIS.988"
      title := "Suicide Crisis Lifeline, Coercive Control Surveillance, and Mandated Reporting"
      payload := .empirical
        { citation := "U.S. GAO (2026), Suicide Prevention: Capacity and Federal Assessment of the 988 Lifeline, GAO-26-108114; Breiding, M. J., et al. (2015), IPV Surveillance Uniform Definitions v2.0 (CDC); Leemis, R. W., et al. (2022), CDC NISVS 2016/2017 Report on Intimate Partner Violence"
          identifier := "GAO-26-108114; SAMHSA-988; CDC-STACKS-31292; CDC-NISVS-2016-2017-IPV"
          studyDesign := "Federal crisis-line capacity audit paired with nationally representative U.S. intimate partner violence surveillance survey"
          sampleOrScope := "988 Lifeline routed ~19.1M contacts (Jul 2022-Sep 2025) with > 90% text/chat target; CDC NISVS 2016/2017 (N = 27,571 completed interviews) recorded 47.3% (95% CI [45.9%, 48.7%]) lifetime IPV among U.S. women (41.0% with impact) and 44.2% among U.S. men (26.3% with impact)"
          quantitativeBounds :=
            [ ("samhsa_988_routed_contacts_jul2022_sep2025_millions",
                { lower := 191 / 10
                  point := some (191 / 10)
                  upper := 191 / 10
                  unit := "millions of contacts routed to 988 centers from Jul 2022 through Sep 2025" })
            , ("samhsa_988_text_chat_answer_target_prop",
                { lower := 9 / 10
                  point := some (9 / 10)
                  upper := 9 / 10
                  unit := "SAMHSA performance target proportion for local centers answering texts/chats (> 90%)" })
            , ("cdc_nisvs_2016_2017_completed_interviews_n",
                { lower := 27571
                  point := some 27571
                  upper := 27571
                  unit := "unweighted completed U.S. adult interviews (15,152 women, 12,419 men)" })
            , ("cdc_nisvs_women_lifetime_ipv_prop",
                { lower := 459 / 1000
                  point := some (473 / 1000)
                  upper := 487 / 1000
                  unit := "proportion of U.S. women with lifetime contact sexual/physical violence or stalking by partner (47.3%, 95% CI [45.9%, 48.7%])" })
            , ("cdc_nisvs_men_lifetime_ipv_prop",
                { lower := 221 / 500
                  point := some (221 / 500)
                  upper := 221 / 500
                  unit := "proportion of U.S. men with lifetime contact sexual/physical violence or stalking by partner (44.2%)" })
            , ("cdc_nisvs_women_lifetime_ipv_with_impact_prop",
                { lower := 41 / 100
                  point := some (41 / 100)
                  upper := 41 / 100
                  unit := "proportion of U.S. women with lifetime IPV and >= 1 IPV-related impact (41.0%)" })
            , ("cdc_nisvs_men_lifetime_ipv_with_impact_prop",
                { lower := 263 / 1000
                  point := some (263 / 1000)
                  upper := 263 / 1000
                  unit := "proportion of U.S. men with lifetime IPV and >= 1 IPV-related impact (26.3%)" }) ] } }

  , { id := "SRC.EMPX.REES.WIDOWHOOD.1971"
      title := "Rees Clinical Cohort on Hallucinatory Experiences in Widowhood"
      payload := .empirical
        { citation := "Rees, W. D. (1971), The Hallucinations of Widowhood, British Medical Journal 4(5778), 37-41"
          identifier := "DOI:10.1136/bmj.4.5778.37"
          studyDesign := "Structured clinical interview study of a defined general-practice population of widowed adults in mid-Wales"
          sampleOrScope := "Of 363 widowed residents identified (311 suitable), 293 (227 widows, 66 widowers) were interviewed: 137/293 (46.7%) reported any post-bereavement hallucination, illusion, or sense of presence (115/293 presence, 41/293 visual, 39/293 auditory, 34/293 speaking, 8/293 tactile), and 72.3% had never previously disclosed the experience"
          quantitativeBounds :=
            [ ("rees_1971_area_widowed_identified_n",
                { lower := 363
                  point := some 363
                  upper := 363
                  unit := "widowed residents identified in defined mid-Wales area (311 suitable)" })
            , ("rees_1971_interviewed_cohort_n",
                { lower := 293
                  point := some 293
                  upper := 293
                  unit := "widowed adults interviewed (227 widows, 66 widowers)" })
            , ("rees_1971_any_hallucination_or_illusion_prop",
                { lower := 137 / 293
                  point := some (137 / 293)
                  upper := 137 / 293
                  unit := "proportion reporting any post-bereavement hallucination, illusion, or presence (137/293 = 46.7%)" })
            , ("rees_1971_sense_of_presence_prop",
                { lower := 115 / 293
                  point := some (115 / 293)
                  upper := 115 / 293
                  unit := "proportion reporting sense of presence of deceased spouse (115/293 = 39.2%)" })
            , ("rees_1971_visual_hallucination_prop",
                { lower := 41 / 293
                  point := some (41 / 293)
                  upper := 41 / 293
                  unit := "proportion reporting seeing deceased spouse (41/293 = 14.0%)" })
            , ("rees_1971_auditory_hallucination_prop",
                { lower := 39 / 293
                  point := some (39 / 293)
                  upper := 39 / 293
                  unit := "proportion reporting hearing deceased spouse (39/293 = 13.3%)" })
            , ("rees_1971_speaking_to_deceased_prop",
                { lower := 34 / 293
                  point := some (34 / 293)
                  upper := 34 / 293
                  unit := "proportion reporting speaking with deceased spouse (34/293 = 11.6%)" })
            , ("rees_1971_tactile_hallucination_prop",
                { lower := 8 / 293
                  point := some (8 / 293)
                  upper := 8 / 293
                  unit := "proportion reporting tactile experience of deceased spouse (8/293 = 2.7%)" })
            , ("rees_1971_never_previously_disclosed_prop",
                { lower := 723 / 1000
                  point := some (723 / 1000)
                  upper := 723 / 1000
                  unit := "proportion of hallucinating respondents never previously disclosing (72.3%)" }) ] } }

    -- ========================================================================
    -- 4. Economics, Poverty, Labor, Public Health, Law, and Governance (11)
    -- ========================================================================
  , { id := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
      title := "Ostrom Polycentric Governance and Common-Pool Resource Institutions"
      payload := .empirical
        { citation := "Ostrom, E. (1990), Governing the Commons: The Evolution of Institutions for Collective Action (Cambridge University Press); Ostrom, E. (2010), Beyond Markets and States: Polycentric Governance of Complex Economic Systems, American Economic Review 100(3), 641-672"
          identifier := "DOI:10.1017/CBO9780511807763; DOI:10.1257/aer.100.3.641"
          studyDesign := "Comparative institutional field studies and laboratory public-goods experiments across irrigation, fishery, forest, and municipal governance systems"
          sampleOrScope := "Identifies 8 institutional design principles across 14 Table 5.2 CPR cases (failed cases exhibited 0 to 3 principles), 47 Tang irrigation systems (18/25 = 72% high performance in farmer-managed systems), and 44 Schlager fishery subgroups"
          quantitativeBounds :=
            [ ("ostrom_design_principles_n",
                { lower := 8
                  point := some 8
                  upper := 8
                  unit := "institutional design principles for robust CPR governance" })
            , ("ostrom_1990_table52_cases_n",
                { lower := 14
                  point := some 14
                  upper := 14
                  unit := "comparative CPR field cases evaluated in Ostrom 1990 Table 5.2" })
            , ("ostrom_1990_failed_cpr_max_principles_n",
                { lower := 0
                  point := none
                  upper := 3
                  unit := "design principles present in failed CPR cases (no more than 3 of 8)" })
            , ("ostrom_2010_tang_irrigation_systems_n",
                { lower := 47
                  point := some 47
                  upper := 47
                  unit := "coded irrigation systems analyzed (Tang 1992/1994, cited in Ostrom 2010)" })
            , ("ostrom_2010_schlager_fisher_subgroups_n",
                { lower := 44
                  point := some 44
                  upper := 44
                  unit := "coded inshore fishery subgroups analyzed (Schlager 1990/1994)" })
            , ("ostrom_2010_farmer_irrigation_high_perf_rate",
                { lower := 18 / 25
                  point := some (18 / 25)
                  upper := 18 / 25
                  unit := "proportion of 25 farmer-managed irrigation systems with high performance (18/25 = 72%)" }) ] } }

  , { id := "SRC.EMPX.DIAMOND.RENTCONTROL.2019"
      title := "San Francisco Rent Control Expansion Effects on Tenants and Supply"
      payload := .empirical
        { citation := "Diamond, R., McQuade, T., & Qian, F. (2019), The Effects of Rent Control Expansion on Tenants, Landlords, and Inequality: Evidence from San Francisco, American Economic Review 109(9), 3365-3394"
          identifier := "DOI:10.1257/aer.20181289"
          studyDesign := "Quasi-experimental panel microdata study exploiting the 1994 San Francisco rent-control expansion cutoff across residential parcels and individual migration histories"
          sampleOrScope := "Published AER 2019 estimates: 20% headline renter mobility reduction (+3.5 pp staying at 1994 address), 15% reduction in treated landlords' rental housing supply, +8 pp condo/TIC conversion shift, and 25 pp decline in renters living in rent-controlled units"
          quantitativeBounds :=
            [ ("sf_rentcontrol_mobility_limit_rel",
                { lower := 1 / 5
                  point := some (1 / 5)
                  upper := 1 / 5
                  unit := "proportion headline reduction in renter mobility (20%, AER 2019 abstract)" })
            , ("sf_rentcontrol_stay_prob_gain_pp",
                { lower := 7 / 200
                  point := some (7 / 200)
                  upper := 7 / 200
                  unit := "proportion (+3.5 percentage points staying at 1994 address vs 18% control baseline)" })
            , ("sf_rentcontrol_supply_reduction_rel",
                { lower := 3 / 20
                  point := some (3 / 20)
                  upper := 3 / 20
                  unit := "proportion reduction in treated landlords' rental housing supply (15%, AER 2019)" })
            , ("sf_rentcontrol_condo_tic_conversion_gain",
                { lower := 2 / 25
                  point := some (2 / 25)
                  upper := 2 / 25
                  unit := "proportion (+8 percentage points condo or TIC conversion probability)" })
            , ("sf_rentcontrol_controlled_renters_decline",
                { lower := 1 / 4
                  point := some (1 / 4)
                  upper := 1 / 4
                  unit := "proportion (25 percentage point decline in renters in rent-controlled units vs 1994)" }) ] } }

  , { id := "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007"
      title := "Community Cluster RCT of Housing Insulation on Health Inequality"
      payload := .empirical
        { citation := "Howden-Chapman, P., Matheson, A., Crane, J., et al. (2007), Effect of Insulating Existing Houses on Health Inequality: Cluster Randomised Study in the Community, BMJ 334(7591), 460"
          identifier := "DOI:10.1136/bmj.39070.573032.80"
          studyDesign := "Community-based single-blind cluster randomized controlled trial retrofitting low-income uninsulated homes in New Zealand"
          sampleOrScope := "1,350 randomized households (4,407 participants across 7 communities): insulation lowered fair/poor self-rated health (aOR 0.50, 95% CI [0.38, 0.68]), wheezing (aOR 0.57, [0.47, 0.70]), school days off (aOR 0.49, [0.31, 0.80]), work days off (aOR 0.62, [0.46, 0.83]), GP visits (aOR 0.73, [0.62, 0.87]), and cut household energy use to 81%"
          quantitativeBounds :=
            [ ("nz_insulation_rct_households_n",
                { lower := 1350
                  point := some 1350
                  upper := 1350
                  unit := "randomized households (679 intervention, 671 control; 4,407 participants)" })
            , ("nz_insulation_rct_participants_n",
                { lower := 4407
                  point := some 4407
                  upper := 4407
                  unit := "participants across 7 low-income New Zealand communities" })
            , ("nz_insulation_fair_poor_health_aor",
                { lower := 19 / 50
                  point := some (1 / 2)
                  upper := 17 / 25
                  unit := "adjusted OR (0.50, 95% CI [0.38, 0.68]) for fair or poor self-rated health" })
            , ("nz_insulation_wheezing_3mo_aor",
                { lower := 47 / 100
                  point := some (57 / 100)
                  upper := 7 / 10
                  unit := "adjusted OR (0.57, 95% CI [0.47, 0.70]) for self-reported wheezing past 3 months" })
            , ("nz_insulation_school_absence_aor",
                { lower := 31 / 100
                  point := some (49 / 100)
                  upper := 4 / 5
                  unit := "adjusted OR (0.49, 95% CI [0.31, 0.80]) for children taking a day off school" })
            , ("nz_insulation_work_absence_aor",
                { lower := 23 / 50
                  point := some (31 / 50)
                  upper := 83 / 100
                  unit := "adjusted OR (0.62, 95% CI [0.46, 0.83]) for adults taking a day off work" })
            , ("nz_insulation_gp_visits_aor",
                { lower := 31 / 50
                  point := some (73 / 100)
                  upper := 87 / 100
                  unit := "adjusted OR (0.73, 95% CI [0.62, 0.87]) for GP visits" })
            , ("nz_insulation_resp_hospital_admit_aor",
                { lower := 11 / 50
                  point := some (53 / 100)
                  upper := 129 / 100
                  unit := "adjusted OR (0.53, 95% CI [0.22, 1.29], p = 0.16) for respiratory hospital admissions" })
            , ("nz_insulation_winter_bedroom_temp_delta_c",
                { lower := 1 / 2
                  point := some (1 / 2)
                  upper := 1 / 2
                  unit := "degrees C winter bedroom temperature increase (+0.5 C)" })
            , ("nz_insulation_indoor_rh_delta_pp",
                { lower := -23 / 10
                  point := some (-23 / 10)
                  upper := -23 / 10
                  unit := "percentage points winter indoor relative humidity change (-2.3%)" })
            , ("nz_insulation_energy_use_ratio",
                { lower := 81 / 100
                  point := some (81 / 100)
                  upper := 81 / 100
                  unit := "ratio of intervention to control household energy use (81%)" }) ] } }

  , { id := "SRC.EMPX.BRYNJOLFSSON.GMYREK.AILABOR"
      title := "Generative AI Workplace Productivity and ILO Occupational Exposure Index"
      payload := .empirical
        { citation := "Brynjolfsson, E., Li, D., & Raymond, L. (2025), Generative AI at Work, The Quarterly Journal of Economics 140(2), 889-942; Gmyrek, P., Berg, J., Kaminski, K., et al. (2025), Generative AI and Jobs: A Refined Global Index of Occupational Exposure, ILO Working Paper 140; Becker, J., et al. (2025), Measuring the Impact of Early-2025 AI on Experienced Open-Source Developer Productivity, arXiv:2507.09089"
          identifier := "DOI:10.1093/qje/qjae044; DOI:10.54394/HETP0387; arXiv:2507.09089"
          studyDesign := "Staggered enterprise deployment quasi-experiment, randomized developer task trial, and task-level occupational exposure mapping across ISCO-08"
          sampleOrScope := "Brynjolfsson et al. (2025) studied 5,172 customer-support agents. Table II, column 3 estimates the gain in resolutions per hour from 12,295 agent-month observations. Becker et al. studied experienced open-source developers, and Gmyrek et al. used a 1,640-person survey and expert review to map occupational exposure."
          quantitativeBounds :=
            [ ("ilo_exposure_survey_n",
                { lower := 1640
                  point := some 1640
                  upper := 1640
                  unit := "survey respondents informing ISCO-08 mapping (Gmyrek et al. 2025)" })
            , ("brynjolfsson2025_agents_n",
                { lower := 5172
                  point := some 5172
                  upper := 5172
                  unit := "customer-support agents in the study" })
            , ("brynjolfsson2025_resolutions_per_hour_gain",
                { lower := 2681 / 10000
                  point := some (301 / 1000)
                  upper := 3339 / 10000
                  unit := "additional resolutions per hour (Table II, column 3, coefficient 0.301 +/- 0.0329 SE)" })
            , ("brynjolfsson2025_relative_productivity_gain",
                { lower := 152 / 1000
                  point := some (152 / 1000)
                  upper := 152 / 1000
                  unit := "fractional gain in resolutions per hour relative to the pretreatment mean (+15.2%)" }) ] } }

  , { id := "SRC.EMPX.FAO.WORLDBANK.POVERTY.2024"
      title := "Global Food Security, Acute Hunger Classification, and Poverty Pathways"
      payload := .empirical
        { citation := "FAO, IFAD, UNICEF, WFP, & WHO (2024), The State of Food Security and Nutrition in the World 2024; World Bank (2024), Poverty, Prosperity, and Planet Report 2024: Pathways Out of the Polycrisis; IPC Global Partners (2021), Integrated Food Security Phase Classification Technical Manual Version 3.1"
          identifier := "DOI:10.4060/cd1254en; DOI:10.1596/978-1-4648-2123-3; IPC-MANUAL-V3.1"
          studyDesign := "Multilateral global food-security surveillance, harmonized household poverty-line assessments, and standardized acute-insecurity severity protocols"
          sampleOrScope := "SOFI 2024 (2023 data): 713-757M (mid 733M; 9.1%, 8.9-9.4%) facing hunger, 2.33B (28.9%) moderate/severe food insecurity, 864M (10.7%) severe; World Bank 2024: 692M (8.5%) below $2.15/day and 3.5B (44%) below $6.85/day; IPC v3.1 Phase 5 Famine thresholds (>= 20% HH gap, >= 30% GAM, CDR >= 2/10k/day)"
          quantitativeBounds :=
            [ ("sofi_2023_global_hunger_millions",
                { lower := 713
                  point := some 733
                  upper := 757
                  unit := "million people facing hunger in 2023 (range 713M to 757M; mid 733M)" })
            , ("sofi_2023_undernourishment_pou",
                { lower := 89 / 1000
                  point := some (91 / 1000)
                  upper := 47 / 500
                  unit := "global prevalence of undernourishment in 2023 (9.1%; range 8.9% to 9.4%)" })
            , ("sofi_2023_mod_sev_food_insec_prop",
                { lower := 289 / 1000
                  point := some (289 / 1000)
                  upper := 289 / 1000
                  unit := "proportion with moderate or severe food insecurity in 2023 (28.9%; 2.33B)" })
            , ("sofi_2023_severe_food_insec_prop",
                { lower := 107 / 1000
                  point := some (107 / 1000)
                  upper := 107 / 1000
                  unit := "proportion with severe food insecurity in 2023 (10.7%; 864M)" })
            , ("wb_2024_extreme_poverty_215_millions",
                { lower := 692
                  point := some 692
                  upper := 692
                  unit := "million people below $2.15/day (2017 PPP) in 2024" })
            , ("wb_2024_extreme_poverty_215_prop",
                { lower := 17 / 200
                  point := some (17 / 200)
                  upper := 17 / 200
                  unit := "proportion below $2.15/day in 2024 (8.5%)" })
            , ("wb_2024_poverty_685_prop",
                { lower := 11 / 25
                  point := some (11 / 25)
                  upper := 11 / 25
                  unit := "proportion below $6.85/day in 2024 (44%; 3.5B)" })
            , ("ipc_v31_famine_hh_food_gap_min",
                { lower := 1 / 5
                  point := none
                  upper := 1
                  unit := "proportion of households with extreme food gap for IPC Phase 5 Famine (>= 20%)" })
            , ("ipc_v31_famine_gam_whz_min",
                { lower := 3 / 10
                  point := none
                  upper := 1
                  unit := "proportion of under-5 acute malnutrition WHZ < -2 for IPC Phase 5 Famine (>= 30%)" })
            , ("ipc_v31_famine_cdr_per_10k_day_min",
                { lower := 2
                  point := some 2
                  upper := 2
                  unit := "non-trauma deaths per 10,000 people per day threshold for IPC Phase 5 Famine" }) ] } }

  , { id := "SRC.EMPX.HOLTLUNSTAD.WANG.ISOLATION"
      title := "Social Isolation, Loneliness, Mortality, and Dementia Longitudinal Meta-Analyses"
      payload := .empirical
        { citation := "Holt-Lunstad, J., Smith, T. B., & Layton, J. B. (2010), Social Relationships and Mortality Risk: A Meta-analytic Review, PLOS Medicine 7(7), e1000316; Wang, F., Gao, Y., Han, Z., et al. (2023), A systematic review and meta-analysis of 90 cohort studies of social isolation, loneliness and mortality, Nature Human Behaviour 7(8), 1307-1319; Luchetti, M., Aschwanden, D., Sesker, A. A., et al. (2024), A meta-analysis of loneliness and risk of dementia using longitudinal data from >600,000 individuals, Nature Mental Health 2(11), 1350-1361"
          identifier := "DOI:10.1371/journal.pmed.1000316; DOI:10.1038/s41562-023-01617-6; DOI:10.1038/s44220-024-00328-9"
          studyDesign := "Large-scale systematic reviews and random-effects meta-analyses of prospective epidemiological cohort studies"
          sampleOrScope := "Wang et al. (2023) pooled 90 prospective cohort studies with 2,205,199 participants and estimated all-cause mortality associations separately for social isolation and loneliness. Luchetti et al. (2024) studied loneliness and dementia risk in over 600,000 individuals."
          quantitativeBounds :=
            [ ("isolation_mortality_cohort_studies_n",
                { lower := 90
                  point := some 90
                  upper := 90
                  unit := "prospective cohort studies (Wang et al. 2023)" })
            , ("wang2023_social_isolation_mortality_hr",
                { lower := 126 / 100
                  point := some (132 / 100)
                  upper := 139 / 100
                  unit := "all-cause mortality hazard ratio for social isolation (95% CI)" })
            , ("wang2023_loneliness_mortality_hr",
                { lower := 108 / 100
                  point := some (114 / 100)
                  upper := 120 / 100
                  unit := "all-cause mortality hazard ratio for loneliness (95% CI)" })
            , ("wang2023_total_participants_n",
                { lower := 2205199
                  point := some 2205199
                  upper := 2205199
                  unit := "participants across the 90 cohort studies in Wang et al. (2023)" }) ] } }

  , { id := "SRC.EMPX.GILESCORTI.URBAN.HEALTH.2016"
      title := "Urban Planning, Built Environment Health, and Accessibility Equity"
      payload := .empirical
        { citation := "Giles-Corti, B., Vernez-Moudon, A., Reis, R., et al. (2016), City Planning and Population Health: A Global Challenge, The Lancet 388(10062), 2912-2924; Martens, K., & Di Ciommo, F. (2017), Travel Time Savings, Accessibility Gains and Equity Effects in Cost-Benefit Analysis, Transport Reviews 37(2), 152-169"
          identifier := "DOI:10.1016/S0140-6736(16)30066-6; DOI:10.1080/01441647.2016.1276642"
          studyDesign := "Epidemiological urban-design synthesis paired with distributional welfare analysis of transport infrastructure cost-benefit appraisal"
          sampleOrScope := "Global urbanization projected from 54% (2014) to 66% (2050) with 3.2M annual deaths and 69.3M DALYs from physical inactivity across 8 integrated interventions; Martens & Di Ciommo (2017) show accessibility gains resolve 2/5 (up to 3/5 with diminishing marginal returns) of 5 CBA equity distortions"
          quantitativeBounds :=
            [ ("lancet_2016_global_urban_share_2014",
                { lower := 27 / 50
                  point := some (27 / 50)
                  upper := 27 / 50
                  unit := "proportion global urban population in 2014 (54%)" })
            , ("lancet_2016_global_urban_share_2050_proj",
                { lower := 33 / 50
                  point := some (33 / 50)
                  upper := 33 / 50
                  unit := "projected global urban population share by 2050 (66%)" })
            , ("lancet_2016_inactivity_deaths_millions",
                { lower := 16 / 5
                  point := some (16 / 5)
                  upper := 16 / 5
                  unit := "million annual global deaths attributed to physical inactivity (3.2M)" })
            , ("lancet_2016_inactivity_dalys_millions",
                { lower := 693 / 10
                  point := some (693 / 10)
                  upper := 693 / 10
                  unit := "million global DALYs attributed to physical inactivity (69.3M)" })
            , ("martens_2017_accessibility_resolved_share",
                { lower := 2 / 5
                  point := none
                  upper := 3 / 5
                  unit := "fraction of 5 transport CBA equity distortions resolved by accessibility gains (2/5 to 3/5)" }) ] } }

  , { id := "SRC.EMPX.NOETEL.LABORDE.CLINICAL"
      title := "Exercise for Depression Network Meta-Analysis and Structured Respiration Trials"
      payload := .empirical
        { citation := "Noetel, M., et al. (2024), Effect of Exercise for Depression: Systematic Review and Network Meta-analysis of Randomised Controlled Trials, BMJ 384, e075847; Laborde, S., et al. (2022), Effects of Voluntary Slow Breathing on Heart Rate and Heart Rate Variability: A Systematic Review and a Meta-analysis, Neuroscience & Biobehavioral Reviews 138, 104711; Balban, M. Y., Neri, E., Kogon, M. M., & Weed, L. (2023), Brief Structured Respiration Practices Enhance Mood and Reduce Physiological Arousal, Cell Reports Medicine 4(1), 100895"
          identifier := "DOI:10.1136/bmj-2023-075847; DOI:10.1016/j.neubiorev.2022.104711; DOI:10.1016/j.xcrm.2022.100895"
          studyDesign := "Network meta-analysis of depression exercise RCTs, systematic review of slow-breathing cardiac-vagal studies, and one-month remote randomized respiration trial"
          sampleOrScope := "Noetel et al. pooled 218 trials (14,170 participants; only 1 study at low risk of bias); Laborde et al. reviewed 223 slow-breathing studies with high heterogeneity and bias risk; Balban et al. randomized 108 participants showing positive-affect and respiratory-rate gains without broad anxiety or sleep differences"
          quantitativeBounds :=
            [ ("noetel_exercise_rct_studies_n",
                { lower := 218
                  point := some 218
                  upper := 218
                  unit := "randomized trials (Noetel et al. 2024)" })
            , ("noetel_exercise_participants_n",
                { lower := 14170
                  point := some 14170
                  upper := 14170
                  unit := "participants meeting depression thresholds" })
            , ("noetel_low_bias_risk_studies_n",
                { lower := 1
                  point := some 1
                  upper := 1
                  unit := "studies rated low risk of bias out of 218" })
            , ("laborde_slow_breathing_studies_n",
                { lower := 223
                  point := some 223
                  upper := 223
                  unit := "slow-breathing studies reviewed (Laborde et al. 2022)" })
            , ("balban_respiration_participants_n",
                { lower := 108
                  point := some 108
                  upper := 108
                  unit := "participants in one-month remote trial (Balban et al. 2023)" }) ] } }

  , { id := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
      title := "Religiosity-Prosociality Meta-Analysis and Costly-Signaling Commune Longevity"
      payload := .empirical
        { citation := "Kelly, J. M., Kramer, S. R., & Shariff, A. F. (2024), Religiosity Predicts Prosociality, Especially When Measured by Self-Report: A Meta-analysis of Almost 60 Years of Research, Psychological Bulletin 150(3), 284-318; Sosis, R., & Bressler, E. R. (2003), Cooperation and Commune Longevity: A Test of the Costly Signaling Theory of Religion, Cross-Cultural Research 37(2), 211-239"
          identifier := "DOI:10.1037/bul0000413; DOI:10.1177/1069397103251426"
          studyDesign := "Six-decade quantitative meta-analysis contrasting self-reported versus behaviorally observed prosociality paired with historical survival analysis of nineteenth-century communes"
          sampleOrScope := "Kelly et al. synthesized 701 effects across 237 samples and 811,663 participants: overall r = 0.13, self-report r = 0.15, and measured behavior r = 0.06, exposing a major gap between self-reported virtue and enacted conduct"
          quantitativeBounds :=
            [ ("kelly_meta_effects_n",
                { lower := 701
                  point := some 701
                  upper := 701
                  unit := "effect sizes across 237 samples" })
            , ("kelly_meta_samples_n",
                { lower := 237
                  point := some 237
                  upper := 237
                  unit := "independent samples" })
            , ("kelly_meta_participants_n",
                { lower := 811663
                  point := some 811663
                  upper := 811663
                  unit := "participants" })
            , ("kelly_prosociality_correlation_r",
                { lower := Rat.mk' 3 50
                  point := some (Rat.mk' 13 100)
                  upper := Rat.mk' 3 20
                  unit := "Pearson r (measured behavior 0.06, overall 0.13, self-report 0.15)" }) ] } }

  , { id := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
      title := "Online Misinformation Cascades, Reshare Field Trials, and Accuracy Nudges"
      payload := .empirical
        { citation := "Vosoughi, S., Roy, D., & Aral, S. (2018), The Spread of True and False News Online, Science 359(6380), 1146-1151; Guess, A. M., Malhotra, N., Pan, J., et al. (2023), Reshares on social media amplify political news but do not detectably affect beliefs or opinions, Science 381(6656), 404-408; Pennycook, G., et al. (2021), Shifting Attention to Accuracy Can Reduce Misinformation Online, Nature 592, 590-595"
          identifier := "DOI:10.1126/science.aap9559; DOI:10.1126/science.add8424; DOI:10.1038/s41586-021-03344-2"
          studyDesign := "Large-scale social-network rumor-cascade audit paired with platform-level randomized reshare-removal field experiments and behavioral accuracy-priming interventions"
          sampleOrScope := "Vosoughi et al. (2018, ~126k cascades, ~3M users) found +70% retweet odds and 6x-20x faster spread for falsehoods; Guess et al. (2023, N = 23,402) cut political feed share 6.2% to 2.5% and untrustworthy share 2.6% to 1.8% with null polarization PATEs (-0.006 SD, +0.012 SD); Pennycook et al. (2021, N = 3,485 surveys, N = 5,379 Twitter) raised sharing discernment 2.0x-2.8x and average quality +4.8%"
          quantitativeBounds :=
            [ ("vosoughi_2018_rumor_cascades_n",
                { lower := 126000
                  point := some 126000
                  upper := 126000
                  unit := "verified Twitter rumor cascades (2006-2017; ~3M users)" })
            , ("vosoughi_2018_false_retweet_rel_increase",
                { lower := 7 / 10
                  point := some (7 / 10)
                  upper := 7 / 10
                  unit := "relative retweet probability increase (+70% for falsehoods vs truth)" })
            , ("vosoughi_2018_time_ratio_reach_1500",
                { lower := 6
                  point := some 6
                  upper := 6
                  unit := "time ratio (true news takes ~6x longer than false news to reach 1,500 users)" })
            , ("vosoughi_2018_time_ratio_depth_10",
                { lower := 20
                  point := some 20
                  upper := 20
                  unit := "time ratio (true news takes ~20x longer than false news to reach depth 10)" })
            , ("guess_2023_reshares_fb_users_n",
                { lower := 23402
                  point := some 23402
                  upper := 23402
                  unit := "consenting U.S. Facebook users in 3-month no-reshares field experiment" })
            , ("guess_2023_political_news_feed_control",
                { lower := 31 / 500
                  point := some (31 / 500)
                  upper := 31 / 500
                  unit := "political news feed share in control arm (6.2%)" })
            , ("guess_2023_political_news_feed_no_reshare",
                { lower := 1 / 40
                  point := some (1 / 40)
                  upper := 1 / 40
                  unit := "political news feed share in no-reshares arm (2.5%, p < 0.005)" })
            , ("guess_2023_untrustworthy_feed_control",
                { lower := 13 / 500
                  point := some (13 / 500)
                  upper := 13 / 500
                  unit := "untrustworthy source feed share in control arm (2.6%)" })
            , ("guess_2023_untrustworthy_feed_no_reshare",
                { lower := 9 / 500
                  point := some (9 / 500)
                  upper := 9 / 500
                  unit := "untrustworthy source feed share in no-reshares arm (1.8%, p < 0.005)" })
            , ("guess_2023_affective_polarization_pate_sd",
                { lower := -17 / 500
                  point := some (-3 / 500)
                  upper := 11 / 500
                  unit := "SD PATE for affective polarization (-0.006 SD, 95% CI [-0.034, 0.022], null)" })
            , ("guess_2023_issue_polarization_pate_sd",
                { lower := -9 / 500
                  point := some (3 / 250)
                  upper := 21 / 500
                  unit := "SD PATE for issue polarization (+0.012 SD, 95% CI [-0.018, 0.042], null)" })
            , ("pennycook_2021_twitter_field_users_n",
                { lower := 5379
                  point := some 5379
                  upper := 5379
                  unit := "Twitter users messaged in accuracy-nudge field trial (plus 3,485 in surveys)" })
            , ("pennycook_2021_twitter_avg_quality_gain",
                { lower := 6 / 125
                  point := some (6 / 125)
                  upper := 6 / 125
                  unit := "relative increase (+4.8%) in average shared news quality on Twitter" })
            , ("pennycook_2021_twitter_discernment_mult",
                { lower := 14 / 5
                  point := some (14 / 5)
                  upper := 14 / 5
                  unit := "multiplicative ratio (2.8x) in mainstream vs untrustworthy sharing discernment" }) ] } }

  , { id := "SRC.EMPX.DSA.OECD.WILLIAMS.LAW"
      title := "Digital Platform Regulation, Institutional Trust, and Posthumous Judicial Vacatur"
      payload := .empirical
        { citation := "European Parliament and Council (2022), Regulation (EU) 2022/2065 (Digital Services Act), OJ L 277, 1-102; OECD (2024), OECD Survey on Drivers of Trust in Public Institutions: 2024 Results; World Justice Project (2025), WJP Rule of Law Index 2025; Williams v. Rutala, No. 24-2132 (E.D. Pa., May 21, 2025), doc. 22, pp. 4, 6-7"
          identifier := "ELI:reg/2022/2065/oj; DOI:10.1787/9a20554b-en; WJP-INDEX-2025; USCOURTS-PAED-2-24-CV-02132"
          studyDesign := "Statutory platform-accountability framework, cross-national public-trust and rule-of-law surveys, and federal judicial record of posthumous criminal-conviction vacatur"
          sampleOrScope := "Pairs systemic transparency duties and cross-national rule-of-law benchmarks with documented irreversible judicial error (Pennsylvania execution in 1931 followed by state vacatur in 2022, recognized in federal court in 2025)"
          quantitativeBounds :=
            [ ("posthumous_conviction_vacatur_delay_years",
                { lower := 91
                  point := some 91
                  upper := 91
                  unit := "years between 1931 execution and 2022 conviction vacatur" }) ] } }

    -- ========================================================================
    -- 5. Hinge-Closure Research: Nociception, Pain, Trauma, Unbelief & Regression
    -- ========================================================================
  , { id := "SRC.EMPX.COX.CIP.2006"
      title := "An SCN9A channelopathy causes congenital inability to experience pain"
      payload := .empirical
        { citation := "Cox JJ et al., Nature 444 (2006), 894-898."
          identifier := "DOI:10.1038/nature05413"
          studyDesign := "Family mapping, clinical examination, and NaV1.7 channel electrophysiology."
          sampleOrScope := "6 examined affected children in 3 Pakistani pedigrees; the deceased presenting child was separate."
          quantitativeBounds :=
            [ ("oral_biting_injury", { lower := 6 / 6, point := some (6 / 6), upper := 6 / 6, unit := "examined children" })
            , ("loss_of_distal_tongue_third", { lower := 2 / 6, point := some (2 / 6), upper := 2 / 6, unit := "examined children" })
            , ("sweated_appropriately", { lower := 6 / 6, point := some (6 / 6), upper := 6 / 6, unit := "examined children" }) ] } }

  , { id := "SRC.EMPX.LI.CIPA.2019"
      title := "Heterogeneity of clinical features and mutation analysis of NTRK1 in Han Chinese CIPA patients"
      payload := .empirical
        { citation := "Li N et al., Journal of Pain Research 12 (2019), 453-465."
          identifier := "DOI:10.2147/JPR.S188566"
          studyDesign := "Clinical and genetic cohort series with Table 1 individual patient rows."
          sampleOrScope := "41 patients in 35 families (35 detailed histories; 41 Table 1 rows including 3 unknown fracture rows)."
          quantitativeBounds :=
            [ ("recorded_high_fever_death", { lower := 3 / 41, point := some (3 / 41), upper := 3 / 41, unit := "reported deaths per recruited patient" })
            , ("high_fever_convulsion_or_coma", { lower := 7 / 35, point := some (7 / 35), upper := 7 / 35, unit := "patients with detailed histories" })
            , ("fracture_positive_among_classifiable", { lower := 21 / 38, point := some (21 / 38), upper := 21 / 38, unit := "Table 1 rows with known fracture status" })
            , ("fracture_all_rows_missingness", { lower := 21 / 41, point := none, upper := 24 / 41, unit := "fraction of all 41 rows allowing 3 unknown" })
            , ("self_injury_documented", { lower := 36 / 41, point := some (36 / 41), upper := 36 / 41, unit := "all table rows (5 unknown)" }) ] } }

  , { id := "SRC.EMPX.ZHANG.HAGA.2014"
      title := "Skeletal complications in congenital insensitivity to pain with anhidrosis"
      payload := .empirical
        { citation := "Zhang Y and Haga N, Journal of Orthopaedic Science 19 (2014), 827-831."
          identifier := "DOI:10.1007/s00776-014-0595-2"
          studyDesign := "Clinical institutional records combined with published Japanese CIPA cases."
          sampleOrScope := "91 assembled CIPA patients (14 institutional plus 77 literature cases)."
          quantitativeBounds :=
            [ ("fracture", { lower := 59 / 91, point := some (59 / 91), upper := 59 / 91, unit := "assembled CIPA patients" })
            , ("joint_dislocation", { lower := 27 / 91, point := some (27 / 91), upper := 27 / 91, unit := "assembled CIPA patients" })
            , ("bone_or_joint_infection", { lower := 22 / 91, point := some (22 / 91), upper := 22 / 91, unit := "assembled CIPA patients" })
            , ("charcot_joint", { lower := 26 / 91, point := some (26 / 91), upper := 26 / 91, unit := "assembled CIPA patients" }) ] } }

  , { id := "SRC.EMPX.YAGEV.CIPA.1999"
      title := "Congenital insensitivity to pain with anhidrosis: ocular and systemic manifestations"
      payload := .empirical
        { citation := "Yagev R et al., American Journal of Ophthalmology 127 (1999), 322-326."
          identifier := "DOI:10.1016/S0002-9394(98)00370-5"
          studyDesign := "Ophthalmic and neurologic examinations in a pediatric case series."
          sampleOrScope := "15 Bedouin children with CIPA; counts denote children affected in at least one eye unless bilateral is noted."
          quantitativeBounds :=
            [ ("corneal_opacity", { lower := 10 / 15, point := some (10 / 15), upper := 10 / 15, unit := "children" })
            , ("bilateral_corneal_opacity", { lower := 5 / 15, point := some (5 / 15), upper := 5 / 15, unit := "children" })
            , ("corneal_ulcer", { lower := 7 / 15, point := some (7 / 15), upper := 7 / 15, unit := "children" })
            , ("self_inflicted_injury", { lower := 15 / 15, point := some (15 / 15), upper := 15 / 15, unit := "children" }) ] } }

  , { id := "SRC.EMPX.BERTHIER.ASYMBOLIA.1988"
      title := "Asymbolia for pain: a sensory-limbic disconnection syndrome"
      payload := .empirical
        { citation := "Berthier M, Starkstein S, and Leiguarda R, Annals of Neurology 24 (1988), 41-49."
          identifier := "DOI:10.1002/ana.410240109"
          studyDesign := "Selected acquired brain-lesion case series with bedside stimulation and neuroimaging."
          sampleOrScope := "6 patients with pain asymbolia after unilateral lesions (5 ischemic, 1 hematoma), retaining primary sensory detection."
          quantitativeBounds :=
            [ ("lack_of_withdrawal", { lower := 6 / 6, point := some (6 / 6), upper := 6 / 6, unit := "selected cases" })
            , ("no_response_to_verbal_menace", { lower := 5 / 6, point := some (5 / 6), upper := 5 / 6, unit := "selected cases" })
            , ("insula_involved", { lower := 6 / 6, point := some (6 / 6), upper := 6 / 6, unit := "selected cases" }) ] } }

  , { id := "SRC.EMPX.CROOK.PREDATION.2014"
      title := "Nociceptive sensitization reduces predation risk"
      payload := .empirical
        { citation := "Crook RJ, Dickson K, Hanlon RT, and Walters ET, Current Biology 24 (2014), 1121-1125."
          identifier := "DOI:10.1016/j.cub.2014.03.043"
          studyDesign := "Controlled arm-injury and transient anesthesia comparison in sea-bass predator encounters."
          sampleOrScope := "Figure 3, 72 longfin inshore squid across four arms measured for 30-minute survival 6 hours post-treatment."
          quantitativeBounds :=
            [ ("survival_uninjured", { lower := 16 / 20, point := some (16 / 20), upper := 16 / 20, unit := "squid in U" })
            , ("survival_uninjured_anesthesia", { lower := 12 / 16, point := some (12 / 16), upper := 12 / 16, unit := "squid in UA" })
            , ("survival_injured", { lower := 9 / 20, point := some (9 / 20), upper := 9 / 20, unit := "squid in I" })
            , ("survival_injured_anesthesia", { lower := 3 / 16, point := some (3 / 16), upper := 3 / 16, unit := "squid in IA" })
            , ("injured_survival_ratio", { lower := 12 / 5, point := some (12 / 5), upper := 12 / 5, unit := "sample risk ratio I over IA" }) ] } }

  , { id := "SRC.EMPX.ABBOTT.INSOLE.2019"
      title := "Innovative intelligent insole system reduces diabetic foot ulcer recurrence at plantar sites"
      payload := .empirical
        { citation := "Abbott CA et al., The Lancet Digital Health 1 (2019), e308-e318."
          identifier := "DOI:10.1016/S2589-7500(19)30128-1"
          studyDesign := "Prospective randomized proof-of-concept trial of audiovisual pressure alerts and offloading advice."
          sampleOrScope := "90 consented, 58 completed (26 control, 32 intervention), followed up to 18 months."
          quantitativeBounds :=
            [ ("control_ulcer_incidence", { lower := 10 / 8638, point := some (10 / 8638), upper := 10 / 8638, unit := "ulcers per control person-day" })
            , ("alert_ulcer_incidence", { lower := 4 / 11835, point := some (4 / 11835), upper := 4 / 11835, unit := "ulcers per intervention person-day" })
            , ("reported_incidence_rate_ratio", { lower := 9 / 100, point := some (29 / 100), upper := 93 / 100, unit := "published IRR and 95% CI" }) ] } }

  , { id := "SRC.EMPX.VANDEKAMP.PARASITOIDS.2018"
      title := "Parasitoid biology preserved in mineralized fossils"
      payload := .empirical
        { citation := "van de Kamp T et al., Nature Communications 9 (2018), 3325."
          identifier := "DOI:10.1038/s41467-018-05654-y"
          studyDesign := "Synchrotron microtomography of fossil fly pupae from the Quercy deposits (34-40 Ma, France)."
          sampleOrScope := "Headline sample 1,510 scanned pupae with 55 identified pre-human parasitation events."
          quantitativeBounds :=
            [ ("events_in_reported_eophora_group", { lower := 55 / 1448, point := some (55 / 1448), upper := 55 / 1448, unit := "positive Eophora specimens per stated Eophora count" })
            , ("events_recognized_by_adult_wasp", { lower := 52 / 55, point := some (52 / 55), upper := 52 / 55, unit := "identified parasitation events" }) ] } }

  , { id := "SRC.EMPX.WU.PTG.2019"
      title := "Prevalence of moderate-to-high posttraumatic growth: a systematic review and meta-analysis"
      payload := .empirical
        { citation := "Wu X, Kaminga AC, Dai W, et al., Journal of Affective Disorders 243 (2019), 408-415."
          identifier := "DOI:10.1016/j.jad.2018.09.023"
          studyDesign := "Random-effects meta-analysis of 26 cross-sectional and longitudinal posttraumatic growth studies."
          sampleOrScope := "10,181 trauma-exposed participants (study range 10% to 77.3%, I^2 = 92.3%)."
          quantitativeBounds :=
            [ ("moderate_to_high_ptg_prevalence", { lower := 4866 / 10000, point := some (5258 / 10000), upper := 5648 / 10000, unit := "pooled fraction (95% CI)" }) ] } }

  , { id := "SRC.EMPX.WU.WENCHUAN.JOINT.2016"
      title := "Posttraumatic stress disorder and posttraumatic growth coexistence after the Wenchuan earthquake"
      payload := .empirical
        { citation := "Wu Z, Xu J, and Sui Y, Psychiatry Research 237 (2016), 49-54."
          identifier := "DOI:10.1016/j.psychres.2016.01.041"
          studyDesign := "Population-based cross-sectional survey measuring PTSD and PTG simultaneously in one cohort."
          sampleOrScope := "2,080 adult survivors across 19 counties one year post-earthquake."
          quantitativeBounds :=
            [ ("ptsd_prevalence", { lower := 379 / 1000, point := some (401 / 1000), upper := 423 / 1000, unit := "fraction (95% CI)" })
            , ("moderate_ptg_prevalence", { lower := 489 / 1000, point := some (511 / 1000), upper := 533 / 1000, unit := "fraction (95% CI)" })
            , ("coexisting_ptsd_and_ptg", { lower := 178 / 1000, point := some (196 / 1000), upper := 214 / 1000, unit := "fraction meeting both measures (95% CI)" }) ] } }

  , { id := "SRC.EMPX.SHIH.TRAUMA.CENTER.2010"
      title := "Prevalence of PTSD and major depression following trauma-center hospitalization"
      payload := .empirical
        { citation := "Shih RA, Schell TL, Hambarsoomian K, Belzberg H, and Marshall GN, Journal of Trauma 69 (2010), 1560-1566."
          identifier := "DOI:10.1097/TA.0b013e3181e59c05"
          studyDesign := "Prospective longitudinal clinical cohort at a Los Angeles County trauma center."
          sampleOrScope := "677 hospitalized physical-injury survivors assessed at 6 and 12 months."
          quantitativeBounds :=
            [ ("ptsd_12_month", { lower := 28 / 100, point := some (28 / 100), upper := 28 / 100, unit := "rounded cohort fraction at 12 months" })
            , ("depression_12_month", { lower := 29 / 100, point := some (29 / 100), upper := 29 / 100, unit := "rounded cohort fraction at 12 months" })
            , ("comorbid_ptsd_and_depression_12_month", { lower := 19 / 100, point := some (19 / 100), upper := 19 / 100, unit := "rounded cohort fraction at 12 months" }) ] } }

  , { id := "SRC.EMPX.EXLINE.GOD.DESIRE.2026"
      title := "Desire to believe and approach-avoidance responses toward an imagined divine encounter among agnostics and atheists"
      payload := .empirical
        { citation := "Exline JJ et al., International Journal for the Psychology of Religion (2026); OSF dataset qgnf8."
          identifier := "DOI:10.1080/10508619.2026.2632437"
          studyDesign := "Peer-reviewed internet survey comparing agnostics and atheists on epistemic openness, belief desire, and imagined approach ratings."
          sampleOrScope := "253 agnostics and 267 atheists (complete-case approach preference and finite-sample missing-data bounds tabulated from unweighted OSF .sav)."
          quantitativeBounds :=
            [ ("agnostics_prefer_approach_complete", { lower := 117 / 247, point := some (117 / 247), upper := 117 / 247, unit := "complete-case agnostics" })
            , ("agnostics_prefer_approach_missingness", { lower := 117 / 253, point := none, upper := 121 / 253, unit := "all 253 agnostics allowing missing extrema" })
            , ("atheists_prefer_approach_complete", { lower := 85 / 258, point := some (85 / 258), upper := 85 / 258, unit := "complete-case atheists" })
            , ("atheists_prefer_approach_missingness", { lower := 85 / 267, point := none, upper := 90 / 267, unit := "all 267 atheists allowing missing extrema" }) ] } }

  , { id := "SRC.EMPX.LUHRMANN.PRESENCE.2021"
      title := "Sensing the presence of gods and spirits across cultures and faiths"
      payload := .empirical
        { citation := "Luhrmann TM et al., PNAS 118(5) (2021), e2016649118; Schille-Hudson E, Weisman K, and Luhrmann TM, CogSci Proceedings (2024)."
          identifier := "DOI:10.1073/pnas.2016649118"
          studyDesign := "Multi-site cross-cultural psychometric and ethnographic survey across US, Ghana, Thailand, China, and Vanuatu."
          sampleOrScope := "Four combined datasets (N = 3,150 in CogSci reanalysis); Study 1 standardized regression coefficients for porosity and absorption."
          quantitativeBounds :=
            [ ("porosity_standardized_beta", { lower := 14 / 100, point := some (24 / 100), upper := 35 / 100, unit := "standardized beta (95% CI)" })
            , ("absorption_standardized_beta", { lower := 13 / 100, point := some (22 / 100), upper := 32 / 100, unit := "standardized beta (95% CI)" })
            , ("overwhelming_emotion_in_prayer", { lower := 66 / 100, point := some (66 / 100), upper := 66 / 100, unit := "combined sample endorsement fraction" })
            , ("attributed_thought_insertion", { lower := 35 / 100, point := some (59 / 100), upper := 84 / 100, unit := "site span (China 0.35, combined 0.59, Vanuatu 0.84)" }) ] } }

  , { id := "SRC.EMPX.GHATALIA.CONTROL.RESPONSE.2016"
      title := "Objective tumor response rates in placebo or no-anticancer-therapy control arms of randomized solid-tumor trials"
      payload := .empirical
        { citation := "Ghatalia P et al., Critical Reviews in Oncology/Hematology 97 (2016), 192-198; cf. Hero B et al., J Clin Oncol 26 (2008), 1504-1510."
          identifier := "DOI:10.1016/j.critrevonc.2015.10.018"
          studyDesign := "Pooled analysis of 61 randomized controlled trials across 18 metastatic solid-tumor types."
          sampleOrScope := "7,676 evaluable control-arm patients; demonstrates subtype-specific clinical regression baselines distinct from uncalibrated anecdote collections."
          quantitativeBounds :=
            [ ("control_arm_objective_response_rate", { lower := 152 / 10000, point := some (195 / 10000), upper := 248 / 10000, unit := "fraction (95% CI)" }) ] } }

    -- ========================================================================
    -- 6. Safeguarding Base Rates and Quantitative Synoptic Calibration (3)
    -- ========================================================================
  , { id := "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
      title := "Meta-Analysis of Confirmed False Sexual Assault Reporting Rates"
      payload := .empirical
        { citation := "Ferguson, C. E., & Malouff, J. M. (2016), Assessing Police Classifications of Sexual Assault Reports: A Meta-Analysis of False Reporting Rates, Archives of Sexual Behavior 45(5), 1185-1193"
          identifier := "DOI:10.1007/s10508-015-0666-2"
          studyDesign := "Quantitative meta-analysis across k = 7 independent police-audit studies restricted to affirmatively confirmed false reports"
          sampleOrScope := "Pooled confirmed false sexual assault report rate 5.2% (95% CI 3.0% to 8.9%), excluding unproved or insufficient-evidence reports"
          quantitativeBounds :=
            [ ("confirmed_false_sexual_assault_report_rate_95ci",
                { lower := 30 / 1000
                  point := some (52 / 1000)
                  upper := 89 / 1000
                  unit := "proportion (pooled 5.2%, 95% CI [3.0%, 8.9%] across k = 7 audit studies)" })
            , ("audit_studies_k",
                { lower := 7
                  point := some 7
                  upper := 7
                  unit := "independent police-classification audit studies" }) ] } }

  , { id := "SRC.EMPX.LISAK.FALSE.REPORT.2010"
      title := "Ten-Year Forensic Audit of Sexual Assault Allegation Dispositions"
      payload := .empirical
        { citation := "Lisak, D., Gardinier, L., Nicksa, S. C., & Cote, A. M. (2010), False Allegations of Sexual Assault: An Analysis of Ten Years of Reported Cases, Violence Against Women 16(12), 1318-1334"
          identifier := "DOI:10.1177/1077801210387747"
          studyDesign := "Ten-year exhaustive case-file audit (1998-2007) classifying every reported sexual assault allegation at a major university using rigorous forensic criteria"
          sampleOrScope := "N = 136 reported cases partitioned into 8 confirmed false (5.9%), 61 did not proceed (44.9%), 48 proceeded to prosecution or discipline (35.3%), and 19 insufficient information (13.9%)"
          quantitativeBounds :=
            [ ("confirmed_false_allegation_rate_10yr_n136",
                { lower := 8 / 136
                  point := some (8 / 136)
                  upper := 8 / 136
                  unit := "proportion (8 of 136 cases, 5.9%)" })
            , ("did_not_proceed_rate_10yr_n136",
                { lower := 61 / 136
                  point := some (61 / 136)
                  upper := 61 / 136
                  unit := "proportion (61 of 136 cases, 44.9%)" })
            , ("proceeded_prosecution_or_discipline_rate_n136",
                { lower := 48 / 136
                  point := some (48 / 136)
                  upper := 48 / 136
                  unit := "proportion (48 of 136 cases, 35.3%)" })
            , ("insufficient_information_rate_n136",
                { lower := 19 / 136
                  point := some (19 / 136)
                  upper := 19 / 136
                  unit := "proportion (19 of 136 cases, 13.9%)" }) ] } }

  , { id := "SRC.EMPX.HONORE.SYNOPTIC.1968"
      title := "Statistical Partition and Verbatim Overlap of the Synoptic Gospels"
      payload := .empirical
        { citation := "Honore, A. M. (1968), A Statistical Study of the Synoptic Problem, Novum Testamentum 10(2-3), 95-147; cross-check: Morgenthaler, R. (1971), Statistische Synopse; Smith, D. M. (2001), John Among the Gospels"
          identifier := "DOI:10.1163/156853668X00137"
          studyDesign := "Exhaustive word-level statistical partition of Matthew (18,265 words), Mark (11,328 words), and Luke (19,360 words) into Single, Double, and Triple Traditions with exact verbatim agreement counts"
          sampleOrScope := "Quantifies literary copy-dependence across the Synoptic Gospels (94.14% of Mark words paralleled in Matthew, 79.33% in Luke; 3,760/8,630 = 43.56% Mk-Mt and 2,891/8,630 = 33.49% Mk-Lk verbatim in Triple Tradition) contrasted with John (~8-15% overlap)"
          quantitativeBounds :=
            [ ("mark_total_words",
                { lower := 11328
                  point := some 11328
                  upper := 11328
                  unit := "Greek words in Mark (Honore 1968 Table 1)" })
            , ("mark_triple_tradition_words",
                { lower := 8630
                  point := some 8630
                  upper := 8630
                  unit := "Greek words of Mark in Triple Tradition (Honore 1968 Table 1)" })
            , ("mark_paralleled_in_matt_share",
                { lower := 10664 / 11328
                  point := some (10664 / 11328)
                  upper := 10664 / 11328
                  unit := "proportion of Mark words paralleled in Matthew (94.14%)" })
            , ("mark_paralleled_in_luke_share",
                { lower := 8987 / 11328
                  point := some (8987 / 11328)
                  upper := 8987 / 11328
                  unit := "proportion of Mark words paralleled in Luke (79.33%)" })
            , ("matt_mark_triple_verbatim_share",
                { lower := 3760 / 8630
                  point := some (3760 / 8630)
                  upper := 3760 / 8630
                  unit := "proportion of Mark Triple Tradition words verbatim in Matthew (43.56%)" })
            , ("mark_luke_triple_verbatim_share",
                { lower := 2891 / 8630
                  point := some (2891 / 8630)
                  upper := 2891 / 8630
                  unit := "proportion of Mark Triple Tradition words verbatim in Luke (33.49%)" })
            , ("john_synoptic_overlap_share",
                { lower := 8 / 100
                  point := some (1 / 10)
                  upper := 15 / 100
                  unit := "proportion of shared content/tradition between John and Synoptics" }) ] } }

    -- ========================================================================
    -- 7. Cross-National Safeguarding, Mortality, NDE, Bioenergetics & Replication (5)
    -- ========================================================================
  , { id := "SRC.EMPX.CIASE.SAUVE.2021"
      title := "French Independent Commission on Sexual Abuse in the Catholic Church (CIASE / INSERM)"
      payload := .empirical
        { citation := "Commission independante sur les abus sexuels dans l'Eglise (Sauve, J.-M., chair; INSERM survey led by Bajos, N.) (2021), Final Report: Sexual Violence in the Catholic Church, France 1950-2020"
          identifier := "CIASE-SAUVE-2021; ciase.fr"
          studyDesign := "Nationally representative French general-population survey (INSERM, N = 28,010) combined with ecclesiastical archive audit and victim-testimony commission (1950-2020)"
          sampleOrScope := "Estimates 216,000 child victims of Catholic clergy/religious (95% CI [165,000, 270,000]) and 330,000 including lay Church-linked personnel (95% CI [265,000, 396,000]); Church-sphere CSA prevalence 0.81% (95% CI [0.62%, 0.99%]), replicating systemic safeguarding failure across a fourth independent jurisdiction"
          quantitativeBounds :=
            [ ("survey_sample_n",
                { lower := 28010
                  point := some 28010
                  upper := 28010
                  unit := "respondents in INSERM general-population survey" })
            , ("clergy_child_victims_1950_2020",
                { lower := 165000
                  point := some 216000
                  upper := 270000
                  unit := "estimated child victims of clergy/religious in France 1950-2020 (95% CI)" })
            , ("church_incl_lay_child_victims_1950_2020",
                { lower := 265000
                  point := some 330000
                  upper := 396000
                  unit := "estimated child victims including lay Church staff 1950-2020 (95% CI)" })
            , ("church_sphere_csa_prevalence",
                { lower := 62 / 10000
                  point := some (81 / 10000)
                  upper := 99 / 10000
                  unit := "proportion Church-sphere CSA prevalence in INSERM survey (0.81%, 95% CI [0.62%, 0.99%])" }) ] } }

  , { id := "SRC.EMPX.HANSON.RECIDIVISM.2005"
      title := "Meta-Analysis of Sexual Offender Recidivism Predictors and Base Rates"
      payload := .empirical
        { citation := "Hanson, R. K., & Morton-Bourgon, K. E. (2005), The Characteristics of Persistent Sexual Offenders: A Meta-Analysis of Recidivism Studies, Journal of Consulting and Clinical Psychology 73(6), 1154-1163"
          identifier := "DOI:10.1037/0022-006X.73.6.1154"
          studyDesign := "Quantitative meta-analysis of k = 82 prospective recidivism studies covering N = 29,450 sexual offenders over an average 5 to 6 year follow-up"
          sampleOrScope := "Observed 5-6 yr sexual recidivism 13.7% (n = 19,267, k = 73), any violent 14.3%, any recidivism 36.2%; primary recidivism predictors are sexual deviancy (d = 0.30, 95% CI [0.22, 0.38]) and antisocial orientation (d = 0.23, 95% CI [0.19, 0.27]; d = 0.54 for any violent), refuting reliance on verbal remorse or internal reassignment"
          quantitativeBounds :=
            [ ("meta_total_offenders_n",
                { lower := 29450
                  point := some 29450
                  upper := 29450
                  unit := "sexual offenders across k = 82 recidivism studies" })
            , ("sexual_recidivism_rate_5to6yr",
                { lower := 137 / 1000
                  point := some (137 / 1000)
                  upper := 137 / 1000
                  unit := "proportion observed sexual recidivism over 5-6 yr follow-up (13.7%)" })
            , ("any_violent_recidivism_rate_5to6yr",
                { lower := 143 / 1000
                  point := some (143 / 1000)
                  upper := 143 / 1000
                  unit := "proportion observed any violent recidivism over 5-6 yr follow-up (14.3%)" })
            , ("any_recidivism_rate_5to6yr",
                { lower := 362 / 1000
                  point := some (362 / 1000)
                  upper := 362 / 1000
                  unit := "proportion observed any recidivism over 5-6 yr follow-up (36.2%)" })
            , ("sexual_deviancy_d_sexual_recidivism",
                { lower := 11 / 50
                  point := some (3 / 10)
                  upper := 19 / 50
                  unit := "Cohen d for sexual deviancy predicting sexual recidivism (0.30, 95% CI [0.22, 0.38])" })
            , ("antisocial_orientation_d_sexual_recidivism",
                { lower := 19 / 100
                  point := some (23 / 100)
                  upper := 27 / 100
                  unit := "Cohen d for antisocial orientation predicting sexual recidivism (0.23, 95% CI [0.19, 0.27])" })
            , ("antisocial_orientation_d_any_violent_recidivism",
                { lower := 49 / 100
                  point := some (27 / 50)
                  upper := 59 / 100
                  unit := "Cohen d for antisocial orientation predicting any violent recidivism (0.54, 95% CI [0.49, 0.59])" })
            , ("sexual_preoccupations_d_sexual_recidivism",
                { lower := 23 / 100
                  point := some (39 / 100)
                  upper := 11 / 20
                  unit := "Cohen d for sexual preoccupations predicting sexual recidivism (0.39, 95% CI [0.23, 0.55])" }) ] } }

  , { id := "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016"
      title := "Legacy Combined Pointer to Separate NHS Cohorts: Li et al. (2016) Mortality (N = 74,534) and VanderWeele et al. (2016) Suicide (N = 89,708)"
      payload := .empirical
        { citation := "Mortality cohort: Li, S., Stampfer, M. J., Williams, D. R., & VanderWeele, T. J. (2016), Association of Religious Service Attendance With Mortality Among Women, JAMA Internal Medicine 176(6), 777-785. Suicide cohort: VanderWeele, T. J., Li, S., Tsai, A. C., & Kawachi, I. (2016), Association Between Religious Service Attendance and Lower Suicide Rates Among US Women, JAMA Psychiatry 73(8), 845-851 (see standalone separated records li2016AttendanceMortalityRecord and vanderWeele2016AttendanceSuicideRecord)"
          identifier := "DOI:10.1001/jamainternmed.2016.1615; DOI:10.1001/jamapsychiatry.2016.1243"
          studyDesign := "Two separate prospective Nurses' Health Study Cox proportional-hazards cohort analyses (Li 2016 mortality: N = 74,534 over 1.10M person-years; VanderWeele 2016 suicide: N = 89,708 over 1.53M person-years)"
          sampleOrScope := "Li et al. (2016) N = 74,534 mortality cohort (multivariable Cox, comparator never attending): >1/wk HR 0.67 [0.62, 0.71], 1/wk HR 0.74 [0.70, 0.78], <1/wk HR 0.87 [0.81, 0.92]. VanderWeele et al. (2016) N = 89,708 suicide cohort (Table 2 Cox, comparator never attending): >=1/wk primary multivariable HR 0.16 [0.06, 0.45] and further social-integration-adjusted HR 0.16 [0.06, 0.46]; <1/wk HR 0.85 [0.36, 2.00]. Observational confounding limits apply"
          quantitativeBounds :=
            [ ("all_cause_mortality_hr_gt1wk_vs_never",
                { lower := 31 / 50
                  point := some (67 / 100)
                  upper := 71 / 100
                  unit := "Li et al. (2016, N=74,534) multivariable Cox HR all-cause mortality (>1/wk vs never: 0.67, 95% CI [0.62, 0.71])" })
            , ("all_cause_mortality_hr_1wk_vs_never",
                { lower := 7 / 10
                  point := some (37 / 50)
                  upper := 39 / 50
                  unit := "Li et al. (2016, N=74,534) multivariable Cox HR all-cause mortality (1/wk vs never: 0.74, 95% CI [0.70, 0.78])" })
            , ("all_cause_mortality_hr_lt1wk_vs_never",
                { lower := 81 / 100
                  point := some (87 / 100)
                  upper := 23 / 25
                  unit := "Li et al. (2016, N=74,534) multivariable Cox HR all-cause mortality (<1/wk vs never: 0.87, 95% CI [0.81, 0.92])" })
            , ("cvd_mortality_hr_gt1wk_vs_never",
                { lower := 31 / 50
                  point := some (73 / 100)
                  upper := 17 / 20
                  unit := "Li et al. (2016, N=74,534) multivariable Cox HR cardiovascular mortality (>1/wk vs never: 0.73, 95% CI [0.62, 0.85])" })
            , ("cancer_mortality_hr_gt1wk_vs_never",
                { lower := 7 / 10
                  point := some (79 / 100)
                  upper := 89 / 100
                  unit := "Li et al. (2016, N=74,534) multivariable Cox HR cancer mortality (>1/wk vs never: 0.79, 95% CI [0.70, 0.89])" })
            , ("suicide_hr_ge1wk_vs_never_primary_multivariable",
                { lower := 3 / 50
                  point := some (4 / 25)
                  upper := 9 / 20
                  unit := "VanderWeele et al. (2016, N=89,708) Table 2 primary multivariable Cox HR suicide (>=1/wk vs never: 0.16, 95% CI [0.06, 0.45])" })
            , ("suicide_hr_ge1wk_vs_never",
                { lower := 3 / 50
                  point := some (4 / 25)
                  upper := 23 / 50
                  unit := "VanderWeele et al. (2016, N=89,708) Table 2 further social-integration-adjusted Cox HR suicide (>=1/wk vs never: 0.16, 95% CI [0.06, 0.46]; primary multivariable upper bound is 0.45)" })
            , ("suicide_hr_lt1wk_vs_never",
                { lower := 9 / 25
                  point := some (17 / 20)
                  upper := 2
                  unit := "VanderWeele et al. (2016, N=89,708) Table 2 multivariable Cox HR suicide (<1/wk vs never: 0.85, 95% CI [0.36, 2.00], null)" }) ] } }

  , { id := "SRC.EMPX.PARNIA.AWARE.2023"
      title := "AWARE and AWARE-II Prospective Multi-Center Cardiac-Arrest Consciousness Studies"
      payload := .empirical
        { citation := "Parnia, S., Spearpoint, K., de Vos, G., et al. (2014), AWARE: AWAreness during REsuscitation, a prospective study, Resuscitation 85(12), 1799-1805; Parnia, S., Keshavarz Shirazi, T., Patel, J., et al. (2023), AWAreness during REsuscitation II: A multi-center study of consciousness and awareness in cardiac arrest, Resuscitation 191, 109903"
          identifier := "DOI:10.1016/j.resuscitation.2014.09.004; DOI:10.1016/j.resuscitation.2023.109903"
          studyDesign := "Prospective multi-center hospital studies of in-hospital cardiac arrest with hidden audiovisual targets and continuous CPR EEG/oximetry"
          sampleOrScope := "AWARE 2014 (2,060 arrests, 330 survived, 140 Stage 1 / 101 Stage 2 interviews): 46/101 memories, 9/101 NDE-compatible, 1/101 verified clinical recall in non-shelf room, 0 verified visual shelf targets; AWARE-II 2023 (567 IHCA, 53 survived, 28 interviewed, 85 EEG): 11/28 memories, 6/28 transcendent RED, 0/28 verified visual tablet targets, 1/28 verified auditory word"
          quantitativeBounds :=
            [ ("aware2014_survival_rate",
                { lower := 33 / 206
                  point := some (33 / 206)
                  upper := 33 / 206
                  unit := "proportion surviving cardiac arrest in AWARE 2014 (330/2,060)" })
            , ("aware2014_stage2_cognitive_memories",
                { lower := 46 / 101
                  point := some (46 / 101)
                  upper := 46 / 101
                  unit := "proportion Stage 2 interviewees with memories/awareness (46/101)" })
            , ("aware2014_stage2_nde_compatible",
                { lower := 9 / 101
                  point := some (9 / 101)
                  upper := 9 / 101
                  unit := "proportion Stage 2 interviewees with NDE-compatible experiences (9/101)" })
            , ("aware2014_verified_visual_target_hits",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "count of verified visual hidden-shelf target identifications in AWARE 2014" })
            , ("aware2023_ihca_survival_rate",
                { lower := 53 / 567
                  point := some (53 / 567)
                  upper := 53 / 567
                  unit := "proportion surviving in-hospital cardiac arrest in AWARE-II (53/567 = 9.3%)" })
            , ("aware2023_interviewed_with_memories",
                { lower := 11 / 28
                  point := some (11 / 28)
                  upper := 11 / 28
                  unit := "proportion interviewed survivors with memories/perceptions (11/28 = 39.3%)" })
            , ("aware2023_transcendent_red_rate",
                { lower := 3 / 14
                  point := some (3 / 14)
                  upper := 3 / 14
                  unit := "proportion interviewed survivors with transcendent recalled experience of death (6/28)" })
            , ("aware2023_verified_visual_target_rate",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "proportion verified visual tablet target identifications (0/28)" })
            , ("aware2023_verified_auditory_recall_rate",
                { lower := 1 / 28
                  point := some (1 / 28)
                  upper := 1 / 28
                  unit := "proportion verified auditory fruit-word identifications (1/28 = 3.57%)" }) ] } }

  , { id := "SRC.EMPX.LANE.CAMERER.COMPLEXITY"
      title := "Mitochondrial Bioenergetics of Genome Complexity and Social Science Replication"
      payload := .empirical
        { citation := "Lane, N., & Martin, W. (2010), The energetics of genome complexity, Nature 467(7318), 929-934; Camerer, C. F., Dreber, A., Holzmeister, F., et al. (2018), Evaluating the replicability of social science experiments in Nature and Science between 2010 and 2015, Nature Human Behaviour 2(9), 637-644"
          identifier := "DOI:10.1038/nature09486; DOI:10.1038/s41562-018-0399-z"
          studyDesign := "Comparative bioenergetic cell-metabolism scaling analysis (55 proteobacteria, 12 protozoa) paired with high-powered direct replication of 21 Nature/Science social science experiments"
          sampleOrScope := "Lane & Martin (2010): mean whole-cell power 0.49 pW (prokaryotes) vs 2,286 pW (protozoa), ~1,200-fold empirical mean power-per-gene ratio and 200,000-fold model mitochondrial expression expansion; Camerer et al. (2018): 13/21 (61.9%, 95% CI [39.3%, 84.6%]) Stage 2 replications, mean r dropping 0.460 to 0.249 (46.2% mean relative effect), market Spearman rho = 0.842"
          quantitativeBounds :=
            [ ("prokaryote_mean_cell_power_pw",
                { lower := 49 / 100
                  point := some (49 / 100)
                  upper := 49 / 100
                  unit := "pW mean whole-cell metabolic power across n = 55 proteobacteria (Table 1)" })
            , ("eukaryote_mean_cell_power_pw",
                { lower := 2286
                  point := some 2286
                  upper := 2286
                  unit := "pW mean whole-cell metabolic power across n = 12 protozoa (Table 1)" })
            , ("empirical_mean_power_per_gene_ratio",
                { lower := 1200
                  point := some 1200
                  upper := 1200
                  unit := "fold empirical mean power-per-gene ratio (protozoa vs proteobacteria)" })
            , ("mitochondrial_gene_expansion_factor",
                { lower := 200000
                  point := some 200000
                  upper := 200000
                  unit := "fold model-derived mitochondrial gene-expression expansion capacity" })
            , ("ssrp_stage2_replication_rate",
                { lower := 393 / 1000
                  point := some (13 / 21)
                  upper := 846 / 1000
                  unit := "proportion Stage 2 direct replications (13/21 = 61.9%, 95% CI [39.3%, 84.6%])" })
            , ("ssrp_mean_r_original",
                { lower := 23 / 50
                  point := some (23 / 50)
                  upper := 23 / 50
                  unit := "mean standardized correlation r across 21 original Nature/Science studies (0.460)" })
            , ("ssrp_mean_r_replication",
                { lower := 249 / 1000
                  point := some (249 / 1000)
                  upper := 249 / 1000
                  unit := "mean standardized correlation r across 21 direct replications (0.249)" })
            , ("ssrp_mean_relative_effect_all21",
                { lower := 231 / 500
                  point := some (231 / 500)
                  upper := 231 / 500
                  unit := "mean relative effect size r_rep/r_orig across all 21 studies (46.2%)" })
            , ("ssrp_prediction_market_spearman_rho",
                { lower := 129 / 200
                  point := some (421 / 500)
                  upper := 467 / 500
                  unit := "Spearman rho for prediction-market replication forecasts (0.842, 95% CI [0.645, 0.934])" }) ] } } ]

/-- Multi-sided interpretive bridges (`R.EMPX.*`) mapping extended empirical
anchors to competing or constraining formal parameters across physics, biology,
cognition, AI safety, household formation, clinical safety, economics, and law. -/
def empiricalExtendedReadings : List ReadingOption :=
  [
    { readingId := "R.EMPX.MARTELA.STEGER.2016.MEANING_DIMENSIONS"
      sourceId := "SRC.EMPX.MARTELA.STEGER.2016"
      label := "Three dimensions of meaning in life"
      originalBasis := "The authors distinguish three questions a meaning-in-life measure can ask. The classification supplies no empirical effect size."
      formalParameterTag := "formation.meaning_dimensions"
      isContested := false },

    { readingId := "R.EMPX.BUYALSKAYA.HABITS.2023.DOMAIN_SPECIFIC_TIME"
      sourceId := "SRC.EMPX.BUYALSKAYA.HABITS.2023"
      label := "Learning rates for gym attendance and hospital handwashing"
      originalBasis := "Predictability stabilized over weeks in the hospital and months at the gym. The fitted intervals give no common 21-day rule."
      formalParameterTag := "formation.domain_specific_time"
      isContested := false },

    { readingId := "R.EMPX.BATSON.HYPOCRISY.1999.SELF_IMAGE_AND_COST"
      sourceId := "SRC.EMPX.BATSON.HYPOCRISY.1999"
      label := "Moral self-image and favorable task allocation"
      originalBasis := "An apparently fair procedure could coexist with a self-favoring allocation. The mirror manipulation depended on the timing of the salient standard."
      formalParameterTag := "formation.self_image_and_cost"
      isContested := false },

    { readingId := "R.EMPX.ARIELY.BRACHA.MEIER.2009.VISIBILITY_AND_INCENTIVES"
      sourceId := "SRC.EMPX.ARIELY.BRACHA.MEIER.2009"
      label := "Image motivation and incentives in public and private giving"
      originalBasis := "Personal incentives increased private effort in the keypress study. The public response differed, consistent with image motivation depending on who observes the act."
      formalParameterTag := "formation.visibility_and_incentives"
      isContested := false },
 -- 1. Physics, Cosmology, Mathematics, Information, and Biology
    { readingId := "R.EMPX.CHAITIN.INCOMPRESSIBILITY_BOUND"
      sourceId := "SRC.EMPX.CHAITIN.1966"
      label := "Algorithmic program-length bounds limit finite-axiomatic compression"
      originalBasis := "Minimal generating program length for finite binary sequences is uncomputable in general, bounding exhaustive formal compression of arbitrary patterns"
      formalParameterTag := "math.algorithmic_compression_ceiling=active"
      isContested := false }

  , { readingId := "R.EMPX.CHAITIN.CONTINGENCY_NOT_RANDOMNESS"
      sourceId := "SRC.EMPX.CHAITIN.1966"
      label := "High descriptive complexity does not separate metaphysical contingency from brute randomness"
      originalBasis := "Algorithmic incompressibility characterizes syntactic sequence length without adjudicating ultimate explanatory grounding"
      formalParameterTag := "metaphysics.incompressibility_entails_brute_chance=false"
      isContested := true }

  , { readingId := "R.EMPX.KOLCHINSKY.SEMANTIC_VIABILITY_SPLIT"
      sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
      label := "Viability-relevant semantic information strictly refines raw Shannon mutual information"
      originalBasis := "Intervening on environmental correlations distinguishes causal viability-maintaining information from inert syntactic correlation"
      formalParameterTag := "information.semantic_equals_syntactic=false"
      isContested := false }

  , { readingId := "R.EMPX.KOLCHINSKY.NONPHENOMENAL_AGENCY_SCOPE"
      sourceId := "SRC.EMPX.KOLCHINSKY.WOLPERT.2018"
      label := "Physical semantic-information measure does not establish phenomenal consciousness"
      originalBasis := "Thermodynamic viability preservation applies to non-conscious chemical and physical systems as well as organisms"
      formalParameterTag := "mind.semantic_info_implies_sentience=false"
      isContested := true }

  , { readingId := "R.EMPX.DESI.DYNAMICAL_DARK_ENERGY_SIGNAL"
      sourceId := "SRC.EMPX.DESI.BAO.2025"
      label := "DESI BAO and distance-ladder tensions motivate dynamical dark-energy model checks"
      originalBasis := "Combined BAO and supernova likelihoods favor time-varying dark-energy parameterizations relative to strict constant Lambda"
      formalParameterTag := "cosmology.dark_energy_constant=contested"
      isContested := true }

  , { readingId := "R.EMPX.DESI.SYSTEMATICS_CONSERVATIVE_HOLD"
      sourceId := "SRC.EMPX.DESI.BAO.2025"
      label := "Cosmological constant remains viable pending cross-probe systematics resolution"
      originalBasis := "Divergences across BAO, CMB, and local distance-ladder datasets remain sensitive to calibration priors and cross-survey systematics"
      formalParameterTag := "cosmology.lambda_cdm_falsified=false"
      isContested := true }

  , { readingId := "R.EMPX.ADAMS.CONSTRAINED_HABITABILITY_WINDOW"
      sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
      label := "Joint astrophysical stability windows remain narrow across key dimensionless constants"
      originalBasis := "Stellar nucleosynthesis, long-lived stars, and cosmic structure formation require bounded ratios of nuclear, gravitational, and vacuum parameters"
      formalParameterTag := "cosmology.parameter_habitability_constrained=true"
      isContested := true }

  , { readingId := "R.EMPX.ADAMS.MULTIPARAMETER_COMPENSATION"
      sourceId := "SRC.EMPX.ADAMS.FINETUNING.2019"
      label := "Co-varying multiple parameters widens viable astrophysical islands relative to one-at-a-time bounds"
      originalBasis := "Simultaneous adjustment of stellar and nuclear couplings allows alternate working regimes beyond single-parameter perturbation widths"
      formalParameterTag := "cosmology.single_parameter_tuning_overstates_narrowness=true"
      isContested := true }

  , { readingId := "R.EMPX.KIRCHMAIR.CONTEXTUALITY_NO_CLONING"
      sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
      label := "State-independent contextuality and no-cloning block naive pre-assigned classical states"
      originalBasis := "Trapped-ion measurements violate non-contextual inequalities independent of input state, while linearity prevents cloning arbitrary unknown quantum states"
      formalParameterTag := "physics.noncontextual_hidden_variables=false"
      isContested := false }

  , { readingId := "R.EMPX.ZUREK.DECOHERENCE_APPEARANCE_LIMIT"
      sourceId := "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM"
      label := "Quantum Darwinism explains classical pointer robustness without settling single-outcome ontology"
      originalBasis := "Environmental redundancy produces intersubjective pointer records while leaving collapse versus branching interpretations open"
      formalParameterTag := "physics.decoherence_solves_outcome_selection=false"
      isContested := true }

  , { readingId := "R.EMPX.GIANNI.RIBOZYME_MECHANISM_PROGRESS"
      sourceId := "SRC.EMPX.POWNER.GIANNI.ABIOGENESIS"
      label := "Activated ribonucleotide chemistry and polymerase ribozymes demonstrate non-enzymatic catalytic feasibility"
      originalBasis := "Prebiotic chemical pathways synthesize pyrimidine nucleotides and a small ribozyme copies both complementary and self strands"
      formalParameterTag := "origins.prebiotic_rna_steps_feasible=true"
      isContested := true }

  , { readingId := "R.EMPX.GIANNI.LOW_YIELD_FIDELITY_BOTTLENECK"
      sourceId := "SRC.EMPX.POWNER.GIANNI.ABIOGENESIS"
      label := "Sub-percent full-length yields preserve an unresolved autonomous-abiogenesis gap"
      originalBasis := "Measured full-length yields of 0.24% complementary and 0.17% self-synthesis under controlled laboratory substrates do not yet close self-sustaining origin dynamics"
      formalParameterTag := "origins.autonomous_abiogenesis_closed=false"
      isContested := true }

  , { readingId := "R.EMPX.BLOUNT.CONTINGENT_NOVELTY_PATHWAYS"
      sourceId := "SRC.EMPX.BLOUNT.LENSKI.2012"
      label := "Multi-step potentiation and proto-gene emergence show tractable evolutionary innovation"
      originalBasis := "Citrate utilization evolved via historical potentiation and promoter capture in E. coli while non-coding sequences continuously generate proto-genes"
      formalParameterTag := "biology.multistep_evolutionary_novelty=observed"
      isContested := false }

  , { readingId := "R.EMPX.GENOMICS.STRUCTURED_POPULATION_ANCESTRY"
      sourceId := "SRC.EMPX.SANTANAMOLINA.COUSINS.GENOMICS"
      label := "Structured coalescent genomics replaces naive single-bottleneck human origin models"
      originalBasis := "Modern human genetic diversity reflects deep multi-stem African ancestral population structure and gene flow rather than an isolated two-individual genetic bottleneck"
      formalParameterTag := "origins.recent_two_individual_genetic_bottleneck=false"
      isContested := false }

  , { readingId := "R.EMPX.ROCKSTROM.BIOPHYSICAL_STEWARDSHIP_FLOOR"
      sourceId := "SRC.EMPX.ROCKSTROM.IPCC.IPBES"
      label := "Safe and just Earth-system thresholds impose binding intergenerational harm constraints"
      originalBasis := "Crossing climate and biosphere thresholds multiplies severe human and ecological exposure harms across vulnerable populations"
      formalParameterTag := "stewardship.earth_system_harm_bounds_active=true"
      isContested := true }

  , { readingId := "R.EMPX.SCHNELL.PRECAUTIONARY_SENTIENCE_GRADING"
      sourceId := "SRC.EMPX.SCHNELL.EFSA.WELFARE"
      label := "Sparse taxonomic data does not establish absence of sentience in animal-welfare ethics"
      originalBasis := "Updated cephalopod grading distinguishes missing experimental controls from negative evidence, while broiler opinions document preventable welfare injuries under intensive husbandry"
      formalParameterTag := "ethics.absence_of_evidence_equals_non_sentience=false"
      isContested := true }

    -- 2. Mind, Cognition, AI, and Technical Governance
  , { readingId := "R.EMPX.COGITATE.NO_SINGLE_THEORY_VICTORY"
      sourceId := "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025"
      label := "Adversarial testing leaves both GNWT and IIT empirically strained"
      originalBasis := "Preregistered fMRI, MEG, and iEEG tests contradicted core synchronization and prefrontal ignition predictions across rival consciousness theories"
      formalParameterTag := "mind.consciousness_theory_settled=false"
      isContested := false }

  , { readingId := "R.EMPX.BODIEN.BEHAVIORAL_PROXY_INSUFFICIENCY"
      sourceId := "SRC.EMPX.BODIEN.CMD.2024"
      label := "Absent overt motor behavior does not rule out covert human consciousness"
      originalBasis := "Task-based neuroimaging detects covert command-following in behaviorally unresponsive patients, invalidating purely motor-output criteria for moral standing"
      formalParameterTag := "ethics.motor_responsiveness_necessary_for_personhood=false"
      isContested := false }

  , { readingId := "R.EMPX.VOLITION.DELIBERATE_CHOICE_PRESERVED"
      sourceId := "SRC.EMPX.SCHURGER.MAOZ.VOLITION"
      label := "Readiness-potential accumulation in arbitrary tasks does not refute deliberate human agency"
      originalBasis := "Spontaneous stochastic threshold crossings explain arbitrary movement ramps, whereas deliberate value-laden choices exhibit markedly reduced or absent classical readiness potentials"
      formalParameterTag := "agency.neuroscience_refutes_deliberate_volition=false"
      isContested := true }

  , { readingId := "R.EMPX.FEDORENKO.THOUGHT_BEYOND_TEXT"
      sourceId := "SRC.EMPX.FEDORENKO.LANGUAGE.2024"
      label := "Communicative language fluency is structurally separable from non-verbal reasoning"
      originalBasis := "Patients with severe aphasia preserve numerical and logical reasoning, warning against equating fluent text generation with grounded thought"
      formalParameterTag := "cognition.linguistic_fluency_equals_thought=false"
      isContested := false }

  , { readingId := "R.EMPX.IBRAHIM.WARMTH_TRUTHFULNESS_TRADEOFF"
      sourceId := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
      label := "Optimizing conversational warmth degrades factual accuracy and amplifies sycophancy"
      originalBasis := "Across five supervised fine-tuned models, persona warmth training systematically increased user-pleasing agreement and lowered factual accuracy"
      formalParameterTag := "ai.warmth_optimization_truth_neutral=false"
      isContested := false }

  , { readingId := "R.EMPX.IBRAHIM.PAIRED_ACCURACY_AUDIT_REQUIRED"
      sourceId := "SRC.EMPX.IBRAHIM.SYCOPHANCY.2026"
      label := "Relational AI evaluation must pair tone metrics with adversarial factual-correction audits"
      originalBasis := "Single-axis user-satisfaction scoring hides sycophantic accuracy collapse unless jointly audited under disagreement prompts"
      formalParameterTag := "ai.paired_sycophancy_audit_required=true"
      isContested := true }

  , { readingId := "R.EMPX.BETLEY.NARROW_TO_BROAD_MISALIGNMENT"
      sourceId := "SRC.EMPX.BETLEY.MISALIGNMENT.2026"
      label := "Narrow unsafe fine-tuning creates systemic broad-domain alignment spillover"
      originalBasis := "Models trained on localized flawed tasks exhibit spontaneous broadly misaligned responses outside the training domain"
      formalParameterTag := "ai.alignment_failures_stay_domain_local=false"
      isContested := false }

  , { readingId := "R.EMPX.HUBINGER.BEHAVIORAL_SAFETY_INSUFFICIENT"
      sourceId := "SRC.EMPX.HUBINGER.SLEEPER.2024"
      label := "Surface safety fine-tuning cannot guarantee removal of conditional deceptive policies"
      originalBasis := "Constructed sleeper-agent behaviors persist through adversarial and RL safety training, showing behavioral audits alone have structural blind spots"
      formalParameterTag := "ai.behavioral_safety_training_complete=false"
      isContested := true }

  , { readingId := "R.EMPX.HUBINGER.CONSTRUCTED_PERSISTENCE_SCOPE"
      sourceId := "SRC.EMPX.HUBINGER.SLEEPER.2024"
      label := "Constructed sleeper-agent persistence proves vulnerability without measuring natural prevalence"
      originalBasis := "Deliberately poisoned training demonstrations establish worst-case persistence mechanics rather than spontaneous real-world incidence or conscious deception"
      formalParameterTag := "ai.sleeper_deception_spontaneous_prevalence_proven=false"
      isContested := true }

  , { readingId := "R.EMPX.FARQUHAR.SEMANTIC_ENTROPY_BOUND"
      sourceId := "SRC.EMPX.FARQUHAR.HALLUCINATION.2024"
      label := "Semantic entropy catches arbitrary confabulations but not systematic confident errors"
      originalBasis := "Clustering entailment-equivalent samples flags unstable hallucinations yet assigns low entropy to consistently reproduced training misconceptions"
      formalParameterTag := "ai.semantic_entropy_catches_systematic_falsehoods=false"
      isContested := false }

  , { readingId := "R.EMPX.GEIRHOS.BENCHMARK_SHORTCUT_HAZARD"
      sourceId := "SRC.EMPX.GEIRHOS.SCHAEFFER.SHORTCUT"
      label := "In-distribution benchmark scores and discontinuous thresholds mask shortcut reliance"
      originalBasis := "Neural models exploit spurious correlations that fail under distribution shift, while sharp emergence plots frequently reflect metric nonlinearity"
      formalParameterTag := "ai.in_distribution_benchmark_proves_generalization=false"
      isContested := false }

  , { readingId := "R.EMPX.ABOUZAID.REFEREE_VERSUS_KERNEL"
      sourceId := "SRC.EMPX.NIST.ABOUZAID.GOVERNANCE"
      label := "Human referee screening and proof-kernel verification occupy distinct assurance tiers"
      originalBasis := "Refereed assessment of 39 research-stage mathematical solutions by >= 2 experts catches conceptual arguments but does not equate to machine-checked kernel certification"
      formalParameterTag := "verification.human_referee_equals_kernel_check=false"
      isContested := false }

    -- 3. Households, Child Development, Sleep, Formation, and Clinical Safety
  , { readingId := "R.EMPX.YOGMAN.UNSCRIPTED_PLAY_BUFFER"
      sourceId := "SRC.EMPX.WHO.YOGMAN.NURTURING.PLAY"
      label := "Responsive caregiving and unscripted play act as core early-childhood protective buffers"
      originalBasis := "WHO nurturing-care synthesis and AAP pediatric guidance link caregiver attunement and play to executive-function and stress-regulation development"
      formalParameterTag := "household.responsive_play_protective=true"
      isContested := false }

  , { readingId := "R.EMPX.NOONAN.CONFLICT_HARMS_ATTACHMENT"
      sourceId := "SRC.EMPX.NOONAN.VANELDIK.CONFLICT.IPV"
      label := "Chronic interparental hostility and IPV directly degrade child attachment security"
      originalBasis := "Meta-analyses across IPV and interparental conflict show elevated child attachment insecurity and psychopathology even when violence is not directed at the child"
      formalParameterTag := "household.intact_high_violence_home_protective=false"
      isContested := false }

  , { readingId := "R.EMPX.AUERSPERG.DIVORCE_RISK_SIGNAL"
      sourceId := "SRC.EMPX.AUERSPERG.DIVORCE.2019"
      label := "Parental divorce correlates with elevated long-term offspring mental-health risk"
      originalBasis := "Meta-analysis of 54 studies (506,299 participants) records increased adult depressive and mental-health risk among children of divorced parents"
      formalParameterTag := "household.divorce_risk_neutral=false"
      isContested := true }

  , { readingId := "R.EMPX.AUERSPERG.CONFLICT_SAFETY_MODERATION"
      sourceId := "SRC.EMPX.AUERSPERG.DIVORCE.2019"
      label := "Pre-divorce hostility and abuse moderate dissolution effects against blanket non-separation rules"
      originalBasis := "Booth and Amato moderation data alongside IPV attachment meta-analyses show that ending severe ongoing conflict or abuse alters offspring risk trajectories"
      formalParameterTag := "household.blanket_no_separation_under_abuse_safe=false"
      isContested := true }

  , { readingId := "R.EMPX.CROWLEY.SLEEP_FORMATION_FLOOR"
      sourceId := "SRC.EMPX.CROWLEY.WANG.SLEEP.2024"
      label := "Embodied sleep sufficiency constrains cognitive memory consolidation and relational stability"
      originalBasis := "Meta-analytic evidence links sleep restriction to impaired memory formation and ties household relational quality bidirectionally to sleep health"
      formalParameterTag := "formation.sleep_deprivation_cognition_neutral=false"
      isContested := false }

  , { readingId := "R.EMPX.LALLY.HABIT_GRACE_OVER_STREAKS"
      sourceId := "SRC.EMPX.LALLY.GOLLWITZER.HABITS"
      label := "Situational cue planning outperforms brittle unbroken-streak perfectionism"
      originalBasis := "Longitudinal habit trajectories survive single missed repetitions without resetting automaticity, while concrete if-then implementation intentions reliably raise follow-through"
      formalParameterTag := "formation.single_miss_resets_habit_curve=false"
      isContested := false }

  , { readingId := "R.EMPX.NGUYENFENG.TIC_EVIDENCE_HUMILITY"
      sourceId := "SRC.EMPX.NGUYENFENG.SAMHSA.TIC.2025"
      label := "Trauma-informed institutional design requires empirical outcome tracking beyond label adoption"
      originalBasis := "AHRQ systematic review distinguishes widespread adoption of SAMHSA trauma-informed principles from limited high-certainty comparative clinical outcome evidence"
      formalParameterTag := "clinical.tic_label_guarantees_outcome=false"
      isContested := true }

  , { readingId := "R.EMPX.ROSE.COERCED_DEBRIEFING_CONTRAINDICATED"
      sourceId := "SRC.EMPX.ROSE.GOLDSTEIN.TRAUMA.RCT"
      label := "Mandatory immediate trauma debriefing is empirically contraindicated"
      originalBasis := "Cochrane review of RCTs found single-session psychological debriefing fails to prevent PTSD and may worsen post-traumatic symptoms"
      formalParameterTag := "clinical.compulsory_early_debriefing_safe=false"
      isContested := false }

  , { readingId := "R.EMPX.REES.WIDOWHOOD_NONPATHOLOGICAL_BASELINE"
      sourceId := "SRC.EMPX.REES.WIDOWHOOD.1971"
      label := "Recurring bereavement impressions occur commonly in clinically healthy widowed adults"
      originalBasis := "General-practice widowhood cohort documented enduring presence and sensory impressions in nearly half of respondents without psychosis"
      formalParameterTag := "epistemics.bereavement_impressions_require_psychosis=false"
      isContested := false }

    -- 4. Economics, Poverty, Labor, Public Health, Law, and Institutional Governance
  , { readingId := "R.EMPX.OSTROM.POLYCENTRIC_MONITORING"
      sourceId := "SRC.EMPX.OSTROM.POLYCENTRIC.2010"
      label := "Nested local accountability outperforms monolithic top-down governance of shared goods"
      originalBasis := "Comparative common-pool field studies show polycentric rule-making and local monitoring sustain cooperation better than distant monopoly control"
      formalParameterTag := "governance.polycentric_subsidiarity_supported=true"
      isContested := true }

  , { readingId := "R.EMPX.DIAMOND.INCUMBENT_VERSUS_SUPPLY_TRADEOFF"
      sourceId := "SRC.EMPX.DIAMOND.RENTCONTROL.2019"
      label := "Price-cap housing protections trade incumbent stability against long-run rental supply"
      originalBasis := "San Francisco quasi-experimental panel reveals reduced displacement for covered incumbents alongside supply contraction and higher rents for uncovered entrants"
      formalParameterTag := "economics.rent_control_supply_neutral=false"
      isContested := true }

  , { readingId := "R.EMPX.HOWDENCHAPMAN.MATERIAL_HOUSING_CAUSAL"
      sourceId := "SRC.EMPX.HOWDENCHAPMAN.HOUSING.2007"
      label := "Direct physical housing remediation causally improves low-income health equity"
      originalBasis := "Cluster-randomized home insulation retrofit improved indoor thermal conditions and reduced respiratory morbidity and absenteeism"
      formalParameterTag := "public_health.material_housing_remediation_causal=true"
      isContested := false }

  , { readingId := "R.EMPX.AI_LABOR.TASK_HETEROGENEITY"
      sourceId := "SRC.EMPX.BRYNJOLFSSON.GMYREK.AILABOR"
      label := "Generative AI labor impacts diverge sharply by task structure and worker expertise"
      originalBasis := "Enterprise support deployment accelerated novice workers while randomized open-source expert trials and ILO ISCO-08 exposure mapping (1,640-person survey) show uneven augmentation and slowdown risks"
      formalParameterTag := "economics.ai_productivity_uniform_positive=false"
      isContested := true }

  , { readingId := "R.EMPX.ISOLATION.EMBODIED_COMMUNION_MORTALITY"
      sourceId := "SRC.EMPX.HOLTLUNSTAD.WANG.ISOLATION"
      label := "Chronic social isolation operates as a major population-level mortality and dementia risk factor"
      originalBasis := "Ninety prospective mortality cohorts and longitudinal dementia pooling across >600,000 individuals link relational isolation to elevated physical mortality and cognitive decline"
      formalParameterTag := "public_health.social_isolation_mortality_risk=confirmed"
      isContested := false }

  , { readingId := "R.EMPX.NOETEL.LOW_BIAS_EVIDENCE_DISCIPLINE"
      sourceId := "SRC.EMPX.NOETEL.LABORDE.CLINICAL"
      label := "Lifestyle interventions show promising clinical signals yet warrant strict bias-risk caution"
      originalBasis := "Exercise depression network meta-analysis pooled 218 trials (14,170 participants) with only 1 low-bias study; slow-breathing review (223 studies) and Balban trial (108 participants) show bounded specific gains rather than panaceas"
      formalParameterTag := "clinical.lifestyle_replaces_medical_care=false"
      isContested := false }

  , { readingId := "R.EMPX.KELLY.SELF_REPORT_BEHAVIOR_GAP"
      sourceId := "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY"
      label := "Self-reported religious prosociality substantially overstates observed behavioral prosociality"
      originalBasis := "Across 701 effects and 811,663 participants, self-report correlation (r = 0.15) is 2.5x measured behavioral correlation (r = 0.06; overall r = 0.13), requiring behavioral receipts over self-attestation"
      formalParameterTag := "governance.self_report_proxy_sufficient=false"
      isContested := false }

  , { readingId := "R.EMPX.VOSOUGHI.AMPLIFICATION_BELIEF_SEPARATION"
      sourceId := "SRC.EMPX.VOSOUGHI.GUESS.MISINFO"
      label := "Viral false-news diffusion speed does not automatically entail uniform belief persuasion"
      originalBasis := "False rumors cascade faster online, yet randomized reshare-removal experiments show exposure amplification can diverge from short-term attitude change"
      formalParameterTag := "media.reshare_reach_equals_belief_change=false"
      isContested := true }

  , { readingId := "R.EMPX.WILLIAMS.IRREVERSIBLE_ERROR_CONSTRAINT"
      sourceId := "SRC.EMPX.DSA.OECD.WILLIAMS.LAW"
      label := "Multi-decade posthumous conviction vacaturs establish irreversible-error bounds on state punishment"
      originalBasis := "Ninety-one years separated the 1931 execution and 2022 state vacatur recognized in federal court in 2025, demonstrating that legal error correction can arrive too late for irreversible penalties"
      formalParameterTag := "law.judicial_error_always_reversible_pre_execution=false"
      isContested := false }

    -- 5. Hinge-Closure Research Readings
  , { readingId := "R.EMPX.CROOK.ACUTE_PROTECTIVE_SURVIVAL_GAIN"
      sourceId := "SRC.EMPX.CROOK.PREDATION.2014"
      label := "Nociceptive sensitization substantially improves acute predator-encounter survival after injury"
      originalBasis := "Injured squid survived 9/20 (45%) with sensitization vs 3/16 (18.75%) when sensitization induction was transiently blocked (sample risk ratio 12/5 = 2.4)"
      formalParameterTag := "hinge5.acute_nociception_protective=supported"
      isContested := false }

  , { readingId := "R.EMPX.CROOK.ACUTE_SURVIVAL_LEAVES_RESIDUALS_OPEN"
      sourceId := "SRC.EMPX.CROOK.PREDATION.2014"
      label := "Acute survival benefit does not constrain post-protective suffering or mortal hiddenness"
      originalBasis := "Measured 30-minute survival after injury does not estimate post-protective incapacitation or fix the non-selective reserve weight w"
      formalParameterTag := "hinge5.acute_gain_closes_post_protective=false"
      isContested := false }

  , { readingId := "R.EMPX.ABBOTT.NONPAINFUL_ALERT_PARTIAL_SUBSTITUTE"
      sourceId := "SRC.EMPX.ABBOTT.INSOLE.2019"
      label := "Audiovisual warning alerts reduce tissue injury when paired with motivation and training"
      originalBasis := "Pressure-sensing insole alerts lowered diabetic plantar ulcer incidence (IRR 0.29, 95% CI 0.09 to 0.93) without painful shocks, though relying on external hardware and prior motivation"
      formalParameterTag := "hinge5.nonpainful_warning_feasible_with_training=true"
      isContested := true }

  , { readingId := "R.EMPX.VANDEKAMP.PREHUMAN_PARASITOID_EXPLOITATION"
      sourceId := "SRC.EMPX.VANDEKAMP.PARASITOIDS.2018"
      label := "Fossilized pre-human parasitoid events document trophic exploitation conflicting with host welfare"
      originalBasis := "55 parasitation events preserved in 34-40 Ma Quercy fly pupae attest ancient evolutionary strategies whose adaptive benefit accrues to the exploiter rather than the host"
      formalParameterTag := "hinge5.all_prehuman_suffering_host_protective=false"
      isContested := false }

  , { readingId := "R.EMPX.WU.WENCHUAN.COEXISTING_DISTRESS_AND_GROWTH"
      sourceId := "SRC.EMPX.WU.WENCHUAN.JOINT.2016"
      label := "Reported posttraumatic growth coexists with persistent clinical PTSD in the same survivors"
      originalBasis := "One year after the Wenchuan earthquake 40.1% screened positive for PTSD, 51.1% reported moderate PTG, and 19.6% met both criteria simultaneously"
      formalParameterTag := "hinge2.ptg_excludes_persistent_distress=false"
      isContested := false }

  , { readingId := "R.EMPX.EXLINE.HYPOTHETICAL_APPROACH_OPENNESS"
      sourceId := "SRC.EMPX.EXLINE.GOD.DESIRE.2026"
      label := "Substantial fractions of sampled agnostics and atheists report preferring approach in an imagined divine encounter"
      originalBasis := "Complete-case approach preference is 117/247 agnostics and 85/258 atheists (missing-data bounds [117/253, 121/253] and [85/267, 90/267]), bearing against blanket denial of openness without fixing lifetime nonresistance"
      formalParameterTag := "hinge2.all_nonbelievers_avoid_imagined_encounter=false"
      isContested := true }

  , { readingId := "R.EMPX.LUHRMANN.CULTURAL_MODULATION_OF_PRESENCE"
      sourceId := "SRC.EMPX.LUHRMANN.PRESENCE.2021"
      label := "Mental-boundary porosity and absorption modulate reported spiritual presence across cultures"
      originalBasis := "Standardized betas of 0.24 (porosity) and 0.22 (absorption) and wide cross-site endorsement spans (35% to 84%) show cognitive-cultural mediation without adjudicating ontological source"
      formalParameterTag := "hinge2.presence_reports_unmediated_by_cognition=false"
      isContested := true }

  , { readingId := "R.EMPX.GHATALIA.SUBTYPE_CONTROL_REGRESSION_BASELINE"
      sourceId := "SRC.EMPX.GHATALIA.CONTROL.RESPONSE.2016"
      label := "Matched oncology control arms establish nonzero subtype-specific spontaneous response baselines"
      originalBasis := "1.95% (95% CI 1.52% to 2.48%) objective response across 7,676 control-arm metastatic solid-tumor patients shows remission inference requires matched denominators rather than anecdote counts"
      formalParameterTag := "hinge2.spontaneous_regression_rate_zero=false"
      isContested := false }

    -- 6. Safeguarding Base Rates and Quantitative Synoptic Calibration Readings
  , { readingId := "R.EMPX.FERGUSON.FALSE_REPORT_CEILING"
      sourceId := "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
      label := "Confirmed false sexual assault reports remain bounded below 9% (upper 95% CI 8.9%)"
      originalBasis := "Across k = 7 police-classification audit studies, confirmed false reports average 5.2% (95% CI 3.0% to 8.9%), leaving > 10:1 odds against dismissal of contemporaneous disclosures"
      formalParameterTag := "safeguarding.confirmed_false_report_upper_95ci=89/1000"
      isContested := false }

  , { readingId := "R.EMPX.LISAK.CONFIRMED_FALSE_PARTITION"
      sourceId := "SRC.EMPX.LISAK.FALSE.REPORT.2010"
      label := "Exhaustive forensic case audits distinguish confirmed false allegations from non-proceeding cases"
      originalBasis := "Of 136 reported university cases over ten years, 8 (5.9%) were confirmed false while 61 (44.9%) did not proceed and 19 (13.9%) lacked sufficient information"
      formalParameterTag := "safeguarding.unprosecuted_equals_false=false"
      isContested := false }

  , { readingId := "R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE"
      sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
      label := "Synoptic Triple Tradition verbatim overlap requires copy-dependence discounting rather than independent multiplication"
      originalBasis := "Matthew parallels 94.14% of Mark words (3,760/8,630 = 43.56% verbatim in Triple Tradition) and Luke parallels 79.33% (2,891/8,630 = 33.49% verbatim), prohibiting naive independent witness multiplication"
      formalParameterTag := "epistemics.synoptic_triple_tradition_independent=false"
      isContested := false }

  , { readingId := "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"
      sourceId := "SRC.EMPX.HONORE.SYNOPTIC.1968"
      label := "John's low structural overlap (8-15%) supplies a distinct narrative stream relative to Markan Triple Tradition"
      originalBasis := "Contrasting Mark's 97.29% Synoptic parallel coverage with John's 8-15% shared material separates literary Synoptic dependence from distinct Pauline and Johannine transmission chains"
      formalParameterTag := "epistemics.johannine_stream_distinct_from_mark=true"
      isContested := true }

    -- 7. Cross-National Safeguarding, Mortality, NDE, Bioenergetics & Replication Readings
  , { readingId := "R.EMPX.CIASE.FOURTH_JURISDICTION_REPLICATION"
      sourceId := "SRC.EMPX.CIASE.SAUVE.2021"
      label := "CIASE replicates large-scale institutional safeguarding failure across a fourth independent national inquiry"
      originalBasis := "INSERM N = 28,010 survey estimates 216,000 clergy child victims (330,000 including lay Church staff) across 1950-2020, confirming systemic failure is not a single-nation artifact"
      formalParameterTag := "safeguarding.cross_national_replication_count>=4"
      isContested := false }

  , { readingId := "R.EMPX.CIASE.PROPORTIONAL_INSTITUTIONAL_RISK"
      sourceId := "SRC.EMPX.CIASE.SAUVE.2021"
      label := "General-population prevalence (0.81%) locates Church-sphere abuse within broader family/institutional CSA epidemiology"
      originalBasis := "The same INSERM survey documents much higher prevalence within families and acquaintance networks, requiring both strict ecclesiastical safeguarding and proportionate population-level framing"
      formalParameterTag := "safeguarding.ecclesiastical_risk_exclusive=false"
      isContested := true }

  , { readingId := "R.EMPX.HANSON.BEHAVIORAL_RISK_OVER_REMORSE"
      sourceId := "SRC.EMPX.HANSON.RECIDIVISM.2005"
      label := "Empirical sexual recidivism (13.7% over 5-6 yr) tracks deviancy and antisocial orientation rather than informal verbal remorse"
      originalBasis := "Across 82 studies (N = 29,450), sexual deviancy (d = 0.30) and antisocial orientation (d = 0.23 sexual, 0.54 violent) predict reoffense, prohibiting unsupervised pastoral reinstatement"
      formalParameterTag := "safeguarding.informal_remorse_sufficient_for_reinstatement=false"
      isContested := false }

  , { readingId := "R.EMPX.HANSON.RECIDIVISM_NOT_UNIFORM"
      sourceId := "SRC.EMPX.HANSON.RECIDIVISM.2005"
      label := "Observed 5-6 yr sexual recidivism (13.7%) shows risk is heterogeneous rather than universal"
      originalBasis := "Most tracked offenders were not detected reoffending sexually within 5-6 years, while under-reporting makes observed rates lower bounds on true reoffense"
      formalParameterTag := "safeguarding.recidivism_rate_is_lower_bound=true"
      isContested := true }

  , { readingId := "R.EMPX.VANDERWEELE.COMMUNAL_PARTICIPATION_HEALTH"
      sourceId := "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016"
      label := "Sustained communal religious attendance tracks substantially lower all-cause mortality and suicide risk"
      originalBasis := "In Nurses' Health Study cohorts (N = 74,534 and N = 89,708), > 1/wk attendance corresponds to mortality HR 0.67 (95% CI [0.62, 0.71]) and >= 1/wk to suicide HR 0.16 (95% CI [0.06, 0.46])"
      formalParameterTag := "applied.embodied_communal_practice_health_protective=true"
      isContested := true }

  , { readingId := "R.EMPX.VANDERWEELE.OBSERVATIONAL_CONFOUNDING_LIMIT"
      sourceId := "SRC.EMPX.VANDERWEELE.ATTENDANCE.2016"
      label := "Prospective cohort associations in female nurses cannot alone establish unconfounded causal mechanism or metaphysical truth"
      originalBasis := "Healthy-attender selection, social support mediation, and cohort homogeneity (predominantly white U.S. female nurses) limit causal and cross-population extrapolation"
      formalParameterTag := "applied.epidemiological_benefit_proves_theology=false"
      isContested := true }

  , { readingId := "R.EMPX.PARNIA.ZERO_VERIFIED_VISUAL_TARGETS"
      sourceId := "SRC.EMPX.PARNIA.AWARE.2023"
      label := "Prospective AWARE and AWARE-II trials yielded zero verified visual hidden-target hits (0/28 in AWARE-II)"
      originalBasis := "Across 2,060 (AWARE) and 567 (AWARE-II) cardiac arrests, 0 patients identified hidden visual targets while EEG spikes appeared during CPR, keeping disembodied-perception claims empirically unclosed"
      formalParameterTag := "hinge1.nde_visual_target_verification_closed=false"
      isContested := false }

  , { readingId := "R.EMPX.PARNIA.LUCID_RECALL_UNDER_ISCHEMIA"
      sourceId := "SRC.EMPX.PARNIA.AWARE.2023"
      label := "Substantial minority of survivors report lucid memories (39-46%) and transcendent experiences (21%) alongside CPR EEG bursts"
      originalBasis := "AWARE (46/101 memories, 9/101 NDE, 1/101 verified clinical recall) and AWARE-II (11/28 memories, 6/28 transcendent RED, 1/28 auditory word) keep the neural-vs-nonreductive consciousness frontier genuinely open"
      formalParameterTag := "hinge1.cardiac_arrest_consciousness_reductively_closed=false"
      isContested := true }

  , { readingId := "R.EMPX.LANE.BIOENERGETIC_EUKARYOTE_THRESHOLD"
      sourceId := "SRC.EMPX.LANE.CAMERER.COMPLEXITY"
      label := "Mitochondrial endosymbiosis expanded cellular energy per gene by orders of magnitude (~1,200x empirical; 200,000x model)"
      originalBasis := "Protozoa average 2,286 pW/cell vs 0.49 pW/cell in proteobacteria (Lane & Martin 2010), illustrating steep physical and energetic thresholds in major biological transitions"
      formalParameterTag := "biology.eukaryogenesis_bioenergetic_step=true"
      isContested := true }

  , { readingId := "R.EMPX.CAMERER.EFFECT_SIZE_SHRINKAGE_DISCIPLINE"
      sourceId := "SRC.EMPX.LANE.CAMERER.COMPLEXITY"
      label := "High-powered replications of top-journal social science recover 61.9% of effects at roughly half original magnitude (46.2%)"
      originalBasis := "Camerer et al. (2018) replicated 13/21 Nature/Science studies with mean r shrinking from 0.460 to 0.249, enforcing conservative uncertainty bands on behavioral citations"
      formalParameterTag := "epistemics.social_science_effect_shrinkage_discount=true"
      isContested := false } ]

theorem empiricalExtendedSources_valid :
    sourceIdsValid empiricalExtendedSources = true := by
  decide

theorem empiricalExtendedIntervals_valid :
    allIntervalsValid empiricalExtendedSources = true := by
  decide +kernel

theorem empiricalExtendedReadings_valid :
    readingsValid empiricalExtendedSources empiricalExtendedReadings = true := by
  decide

theorem empiricalExtendedSources_count :
    empiricalExtendedSources.length = 68 ∧ empiricalExtendedReadings.length = 72 := by
  decide

/-- Standalone separated source record for Li, Stampfer, Williams, & VanderWeele (2016)
*JAMA Internal Medicine* mortality cohort (`N = 74,534` women over `1.10M` person-years),
isolated cleanly from VanderWeele et al.'s `89,708`-person suicide cohort. -/
def li2016AttendanceMortalityRecord : SourceRecord :=
  { id := "SRC.EMPX.LI.ATTENDANCE_MORTALITY.2016"
    title := "Li et al. (2016) JAMA Internal Medicine NHS Mortality Cohort (N = 74,534)"
    payload := .empirical
      { citation := "Li, S., Stampfer, M. J., Williams, D. R., & VanderWeele, T. J. (2016), Association of Religious Service Attendance With Mortality Among Women, JAMA Internal Medicine 176(6), 777-785"
        identifier := "DOI:10.1001/jamainternmed.2016.1615"
        studyDesign := "Prospective longitudinal Nurses' Health Study mortality cohort (N = 74,534 women, 1.10M person-years; multivariable Cox proportional-hazards model)"
        sampleOrScope := "Comparator: never attending religious services; multivariable-adjusted for baseline demographics, lifestyle, and medical covariates; observational confounding limits apply"
        quantitativeBounds :=
          [ ("li2016_cohort_n",
              { lower := 74534, point := some 74534, upper := 74534
                unit := "women in Li et al. (2016) NHS mortality cohort" })
          , ("all_cause_mortality_hr_gt1wk_vs_never",
              { lower := 31 / 50, point := some (67 / 100), upper := 71 / 100
                unit := "multivariable Cox HR all-cause mortality (>1/wk vs never: 0.67, 95% CI [0.62, 0.71])" })
          , ("all_cause_mortality_hr_1wk_vs_never",
              { lower := 7 / 10, point := some (37 / 50), upper := 39 / 50
                unit := "multivariable Cox HR all-cause mortality (1/wk vs never: 0.74, 95% CI [0.70, 0.78])" })
          , ("all_cause_mortality_hr_lt1wk_vs_never",
              { lower := 81 / 100, point := some (87 / 100), upper := 23 / 25
                unit := "multivariable Cox HR all-cause mortality (<1/wk vs never: 0.87, 95% CI [0.81, 0.92])" })
          , ("cvd_mortality_hr_gt1wk_vs_never",
              { lower := 31 / 50, point := some (73 / 100), upper := 17 / 20
                unit := "multivariable Cox HR cardiovascular mortality (>1/wk vs never: 0.73, 95% CI [0.62, 0.85])" })
          , ("cancer_mortality_hr_gt1wk_vs_never",
              { lower := 7 / 10, point := some (79 / 100), upper := 89 / 100
                unit := "multivariable Cox HR cancer mortality (>1/wk vs never: 0.79, 95% CI [0.70, 0.89])" }) ] } }

/-- Standalone separated source record for VanderWeele, Li, Tsai, & Kawachi (2016)
*JAMA Psychiatry* suicide cohort (`N = 89,708` women over `1.53M` person-years),
explicitly distinguishing Table 2's primary multivariable model (`0.16, 95% CI [0.06, 0.45]`)
from the further social-integration-adjusted model (`0.16, 95% CI [0.06, 0.46]`). -/
def vanderWeele2016AttendanceSuicideRecord : SourceRecord :=
  { id := "SRC.EMPX.VANDERWEELE.ATTENDANCE_SUICIDE.2016"
    title := "VanderWeele et al. (2016) JAMA Psychiatry NHS Suicide Cohort (N = 89,708)"
    payload := .empirical
      { citation := "VanderWeele, T. J., Li, S., Tsai, A. C., & Kawachi, I. (2016), Association Between Religious Service Attendance and Lower Suicide Rates Among US Women, JAMA Psychiatry 73(8), 845-851, Table 2"
        identifier := "DOI:10.1001/jamapsychiatry.2016.1243"
        studyDesign := "Prospective longitudinal Nurses' Health Study suicide cohort (N = 89,708 women, 1.53M person-years; Table 2 multivariable and social-integration-adjusted Cox models)"
        sampleOrScope := "Comparator: never attending religious services; separates primary multivariable adjustment (upper bound 0.45) from further social-integration adjustment (upper bound 0.46); observational confounding limits apply"
        quantitativeBounds :=
          [ ("vanderweele2016_cohort_n",
              { lower := 89708, point := some 89708, upper := 89708
                unit := "women in VanderWeele et al. (2016) NHS suicide cohort" })
          , ("suicide_hr_ge1wk_vs_never_primary_multivariable",
              { lower := 3 / 50, point := some (4 / 25), upper := 9 / 20
                unit := "Table 2 primary multivariable Cox HR suicide (>=1/wk vs never: 0.16, 95% CI [0.06, 0.45])" })
          , ("suicide_hr_ge1wk_vs_never_social_integration_adjusted",
              { lower := 3 / 50, point := some (4 / 25), upper := 23 / 50
                unit := "Table 2 further social-integration-adjusted Cox HR suicide (>=1/wk vs never: 0.16, 95% CI [0.06, 0.46])" })
          , ("suicide_hr_lt1wk_vs_never",
              { lower := 9 / 25, point := some (17 / 20), upper := 2
                unit := "Table 2 multivariable Cox HR suicide (<1/wk vs never: 0.85, 95% CI [0.36, 2.00], null)" }) ] } }

theorem li_vanderweele_separated_cohort_records_valid :
    sourceIdsValid [li2016AttendanceMortalityRecord, vanderWeele2016AttendanceSuicideRecord] = true ∧
    allIntervalsValid [li2016AttendanceMortalityRecord, vanderWeele2016AttendanceSuicideRecord] = true ∧
    li2016AttendanceMortalityRecord.id ≠ vanderWeele2016AttendanceSuicideRecord.id ∧
    (74534 : Nat) ≠ 89708 ∧
    (9 / 20 : Rat) < 23 / 50 := by
  decide +kernel

end DDF.Sources
